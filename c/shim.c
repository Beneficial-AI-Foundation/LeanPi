#include <lean/lean.h>
#include <curl/curl.h>
#include <errno.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

struct request {
  CURL *easy;
  CURLM *multi;
  struct curl_slist *request_headers;
  lean_object *chunk;
  char *headers;
  size_t header_size;
  long status;
  CURLcode result;
  int added, done, paused, headers_complete, aborted;
};

static lean_obj_res ok(lean_obj_arg value) {
  return lean_io_result_mk_ok(value);
}

static lean_obj_res failure(const char *message) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}

static void close_request(struct request *req) {
  if (req->added) curl_multi_remove_handle(req->multi, req->easy);
  if (req->easy) curl_easy_cleanup(req->easy);
  if (req->multi) curl_multi_cleanup(req->multi);
  curl_slist_free_all(req->request_headers);
  if (req->chunk) lean_dec(req->chunk);
  free(req->headers);
  *req = (struct request){0};
}

static void finalize_request(void *data) {
  close_request(data);
  free(data);
}

static void visit_request(void *data, b_lean_obj_arg visit) {
  // The private chunk is a byte array and cannot reference other Lean objects.
  (void)data;
  (void)visit;
}

static pthread_once_t init_once = PTHREAD_ONCE_INIT;
static lean_external_class *request_class;
static CURLcode init_result;

static void init_curl(void) {
  init_result = curl_global_init(CURL_GLOBAL_DEFAULT);
  request_class = lean_register_external_class(finalize_request, visit_request);
}

static size_t receive_body(char *data, size_t size, size_t count, void *ctx) {
  struct request *req = ctx;
  size_t length = size * count;
  if (!length) return 0;
  if (req->chunk) {
    req->paused = 1;
    return CURL_WRITEFUNC_PAUSE;
  }
  req->chunk = lean_alloc_sarray(1, length, length);
  memcpy(lean_sarray_cptr(req->chunk), data, length);
  return length;
}

static size_t receive_header(char *data, size_t size, size_t count, void *ctx) {
  struct request *req = ctx;
  size_t length = size * count;
  if (length >= 5 && memcmp(data, "HTTP/", 5) == 0) {
    req->status = 0;
    req->header_size = 0;
    req->headers_complete = 0;
  } else if ((length == 2 && memcmp(data, "\r\n", 2) == 0) ||
             (length == 1 && data[0] == '\n')) {
    long status = 0;
    curl_easy_getinfo(req->easy, CURLINFO_RESPONSE_CODE, &status);
    if (status >= 200 || status == 101) {
      req->status = status;
      req->headers_complete = 1;
    }
  } else if (!req->headers_complete) {
    if (length > 256 * 1024 - req->header_size) return 0;
    char *headers = realloc(req->headers, req->header_size + length);
    if (!headers) return 0;
    req->headers = headers;
    memcpy(headers + req->header_size, data, length);
    req->header_size += length;
  }
  return length;
}

lean_obj_res leanpi_curl_version(lean_obj_arg unit) {
  (void)unit;
  return ok(lean_mk_string(curl_version()));
}

lean_obj_res leanpi_curl_open(b_lean_obj_arg method, b_lean_obj_arg url,
                             b_lean_obj_arg headers, b_lean_obj_arg body) {
  pthread_once(&init_once, init_curl);
  if (init_result != CURLE_OK) return failure("Could not initialize libcurl");
  struct request *req = calloc(1, sizeof(*req));
  if (!req) return failure("Could not allocate HTTP request");
  req->easy = curl_easy_init();
  req->multi = curl_multi_init();
  if (!req->easy || !req->multi) goto fail;

  for (size_t i = 0; i < lean_array_size(headers); ++i) {
    lean_object *header = lean_array_get_core(headers, i);
    struct curl_slist *list = curl_slist_append(req->request_headers, lean_string_cstr(header));
    if (!list) goto fail;
    req->request_headers = list;
  }

#define SETOPT(option, value) \
  do { if (curl_easy_setopt(req->easy, option, value) != CURLE_OK) goto fail; } while (0)
  SETOPT(CURLOPT_URL, lean_string_cstr(url));
  SETOPT(CURLOPT_PROTOCOLS_STR, "http,https");
  SETOPT(CURLOPT_NOSIGNAL, 1L);
  SETOPT(CURLOPT_CONNECTTIMEOUT_MS, 30000L);
  SETOPT(CURLOPT_SUPPRESS_CONNECT_HEADERS, 1L);
  SETOPT(CURLOPT_ACCEPT_ENCODING, "");
  SETOPT(CURLOPT_HTTPHEADER, req->request_headers);
  SETOPT(CURLOPT_WRITEFUNCTION, receive_body);
  SETOPT(CURLOPT_WRITEDATA, req);
  SETOPT(CURLOPT_HEADERFUNCTION, receive_header);
  SETOPT(CURLOPT_HEADERDATA, req);
  const char *verb = lean_string_cstr(method);
  if (lean_sarray_size(body) || strcmp(verb, "POST") == 0) {
    SETOPT(CURLOPT_POSTFIELDSIZE_LARGE, (curl_off_t)lean_sarray_size(body));
    SETOPT(CURLOPT_COPYPOSTFIELDS, lean_sarray_cptr(body));
  }
  if (strcmp(verb, "HEAD") == 0) SETOPT(CURLOPT_NOBODY, 1L);
  SETOPT(CURLOPT_CUSTOMREQUEST, verb);
#undef SETOPT

  if (curl_multi_add_handle(req->multi, req->easy) != CURLM_OK) goto fail;
  req->added = 1;
  return ok(lean_alloc_external(request_class, req));

fail:
  finalize_request(req);
  return failure("Could not open HTTP request");
}

static int64_t monotonic_ms(void) {
  struct timespec now;
  clock_gettime(CLOCK_MONOTONIC, &now);
  return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

static lean_obj_res some_bytes(lean_obj_arg bytes) {
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, bytes);
  return ok(some);
}

lean_obj_res leanpi_curl_next(b_lean_obj_arg handle, uint32_t timeout_ms) {
  struct request *req = lean_get_external_data(handle);
  if (req->aborted) return failure("HTTP request aborted");
  if (!req->multi) return failure("HTTP request closed");
  int64_t deadline = monotonic_ms() + timeout_ms;

  for (;;) {
    if (req->chunk) {
      lean_object *chunk = req->chunk;
      req->chunk = NULL;
      return some_bytes(chunk);
    }
    if (req->done) {
      if (req->result != CURLE_OK) return failure(curl_easy_strerror(req->result));
      return ok(lean_box(0)); // none is end of stream.
    }
    if (req->paused) {
      req->paused = 0;
      CURLcode rc = curl_easy_pause(req->easy, CURLPAUSE_CONT);
      if (rc != CURLE_OK) {
        req->result = rc;
        req->done = 1;
        continue;
      }
    }
    int running, messages;
    CURLMcode rc = curl_multi_perform(req->multi, &running);
    if (rc != CURLM_OK) return failure(curl_multi_strerror(rc));
    CURLMsg *msg = curl_multi_info_read(req->multi, &messages);
    if (msg && msg->msg == CURLMSG_DONE) {
      req->done = 1;
      req->result = msg->data.result;
    }
    if (req->chunk || req->done) continue;
    int64_t remaining = deadline - monotonic_ms();
    if (remaining <= 0) return some_bytes(lean_alloc_sarray(1, 0, 0));
    int wait_ms = remaining > INT_MAX ? INT_MAX : (int)remaining;
    rc = curl_multi_poll(req->multi, NULL, 0, wait_ms, NULL);
    if (rc != CURLM_OK) return failure(curl_multi_strerror(rc));
  }
}

lean_obj_res leanpi_curl_status(b_lean_obj_arg handle) {
  struct request *req = lean_get_external_data(handle);
  return ok(lean_box((size_t)req->status));
}

lean_obj_res leanpi_curl_headers(b_lean_obj_arg handle) {
  struct request *req = lean_get_external_data(handle);
  size_t length = req->headers_complete ? req->header_size : 0;
  lean_object *bytes = lean_alloc_sarray(1, length, length);
  if (length) memcpy(lean_sarray_cptr(bytes), req->headers, length);
  return ok(bytes);
}

lean_obj_res leanpi_curl_close(b_lean_obj_arg handle) {
  close_request(lean_get_external_data(handle));
  return ok(lean_box(0));
}

lean_obj_res leanpi_curl_abort(b_lean_obj_arg handle) {
  struct request *req = lean_get_external_data(handle);
  close_request(req);
  req->aborted = 1;
  return ok(lean_box(0));
}

static volatile sig_atomic_t interrupted;
static atomic_flag catching_signals = ATOMIC_FLAG_INIT;
static struct sigaction old_int, old_term, old_hup, old_pipe;
static struct termios saved_terminal;

static void request_interrupt(int signal_number) {
  interrupted = signal_number;
}

lean_obj_res leanpi_terminal_catch_signals(lean_obj_arg unit) {
  (void)unit;
  if (atomic_flag_test_and_set(&catching_signals)) return failure("Terminal input is already active");
  struct sigaction action = {.sa_handler = request_interrupt};
  sigemptyset(&action.sa_mask);
  interrupted = 0;
  if (sigaction(SIGINT, &action, &old_int) != 0) goto fail;
  if (sigaction(SIGTERM, &action, &old_term) != 0) goto restore_int;
  if (sigaction(SIGHUP, &action, &old_hup) != 0) goto restore_term;
  action.sa_handler = SIG_IGN;
  if (sigaction(SIGPIPE, &action, &old_pipe) != 0) goto restore_hup;
  return ok(lean_box(0));

restore_hup:
  sigaction(SIGHUP, &old_hup, NULL);
restore_term:
  sigaction(SIGTERM, &old_term, NULL);
restore_int:
  sigaction(SIGINT, &old_int, NULL);
fail:
  atomic_flag_clear(&catching_signals);
  return failure("Could not install terminal signal handlers");
}

lean_obj_res leanpi_terminal_restore_signals(lean_obj_arg unit) {
  (void)unit;
  sigaction(SIGPIPE, &old_pipe, NULL);
  sigaction(SIGHUP, &old_hup, NULL);
  sigaction(SIGTERM, &old_term, NULL);
  sigaction(SIGINT, &old_int, NULL);
  atomic_flag_clear(&catching_signals);
  return ok(lean_box(0));
}

uint8_t leanpi_terminal_interrupted(lean_obj_arg unit) {
  (void)unit;
  return interrupted != 0;
}

uint32_t leanpi_terminal_exit_code(lean_obj_arg unit) {
  (void)unit;
  return interrupted ? 128 + (uint32_t)interrupted : 0;
}

lean_obj_res leanpi_rpc_read_stdin(lean_obj_arg unit) {
  (void)unit;
  struct pollfd fd = {.fd = STDIN_FILENO, .events = POLLIN};
  int ready = poll(&fd, 1, 100);
  if (ready == 0 || (ready < 0 && errno == EINTR))
    return some_bytes(lean_alloc_sarray(1, 0, 0));
  if (ready < 0) return failure("Could not poll RPC stdin");
  unsigned char data[16384];
  ssize_t count = read(fd.fd, data, sizeof(data));
  if (count < 0 && errno == EINTR) return some_bytes(lean_alloc_sarray(1, 0, 0));
  if (count < 0) return failure("Could not read RPC stdin");
  if (count == 0) return ok(lean_box(0));
  lean_object *bytes = lean_alloc_sarray(1, (size_t)count, (size_t)count);
  memcpy(lean_sarray_cptr(bytes), data, (size_t)count);
  return some_bytes(bytes);
}

lean_obj_res leanpi_terminal_save(lean_obj_arg unit) {
  (void)unit;
  if (tcgetattr(STDIN_FILENO, &saved_terminal) != 0)
    return failure("Could not save terminal settings");
  return ok(lean_box(0));
}

lean_obj_res leanpi_terminal_restore(lean_obj_arg unit) {
  (void)unit;
  // Flush unprocessed raw input when returning to canonical mode.
  while (tcsetattr(STDIN_FILENO, TCSAFLUSH, &saved_terminal) != 0) {
    if (errno != EINTR) return failure("Could not restore terminal settings");
  }
  return ok(lean_box(0));
}

lean_obj_res leanpi_terminal_read_byte(uint32_t timeout_ms) {
  struct pollfd fd = {.fd = STDIN_FILENO, .events = POLLIN};
  int ready = poll(&fd, 1, (int)timeout_ms);
  if (ready == 0 || (ready < 0 && errno == EINTR)) return ok(lean_box_uint32(256));
  if (ready < 0) return failure("Could not poll terminal input");
  unsigned char byte;
  ssize_t count = read(fd.fd, &byte, 1);
  if (count < 0 && errno == EINTR) return ok(lean_box_uint32(256));
  if (count < 0) return failure("Could not read terminal input");
  return ok(lean_box_uint32(count == 0 ? 257 : byte));
}
