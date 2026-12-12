#ifdef __linux__
#define _GNU_SOURCE
#endif

#include <lean/lean.h>
#include <curl/curl.h>
#ifdef __APPLE__
#include <CoreFoundation/CoreFoundation.h>
#else
#include <sys/syscall.h>
#include <utf8proc.h>
#endif
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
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

static lean_obj_res file_error(const char *action, const char *path, int err) {
  char message[PATH_MAX + 128];
  snprintf(message, sizeof(message), "%s '%s': %s", action, path, strerror(err));
  return failure(message);
}

lean_obj_res leanpi_bash_read_pipe(b_lean_obj_arg handle) {
  // Lean 4.36 stores a FILE* in IO.FS.Handle's external object (runtime/io.cpp).
  int fd = fileno((FILE *)lean_get_external_data(handle));
  if (fd < 0) return file_error("Cannot access capture pipe", "bash", errno);
  struct pollfd pipe = {.fd = fd, .events = POLLIN};
  int ready;
  do { ready = poll(&pipe, 1, 0); } while (ready < 0 && errno == EINTR);
  if (ready < 0) return file_error("Cannot poll capture pipe", "bash", errno);
  if (ready == 0) return ok(lean_box(0));
  uint8_t buf[16384];
  ssize_t n;
  do { n = read(fd, buf, sizeof(buf)); } while (n < 0 && errno == EINTR);
  if (n < 0) return file_error("Cannot read capture pipe", "bash", errno);
  lean_object *bytes = lean_alloc_sarray(1, (size_t)n, (size_t)n);
  if (n > 0) memcpy(lean_sarray_cptr(bytes), buf, (size_t)n);
  lean_object *result = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(result, 0, bytes);
  return ok(result);
}

lean_obj_res leanpi_edit_nfkc(b_lean_obj_arg value) {
#ifdef __APPLE__
  CFStringRef input = CFStringCreateWithBytes(NULL, (const UInt8 *)lean_string_cstr(value),
      (CFIndex)lean_string_size(value) - 1, kCFStringEncodingUTF8, false);
  if (!input) return failure("Could not read Unicode edit text");
  CFMutableStringRef text = CFStringCreateMutableCopy(NULL, 0, input);
  CFRelease(input);
  if (!text) return failure("Could not allocate Unicode edit text");
  CFStringNormalize(text, kCFStringNormalizationFormKC);
  CFRange range = CFRangeMake(0, CFStringGetLength(text));
  CFIndex size = 0;
  CFStringGetBytes(text, range, kCFStringEncodingUTF8, 0, false, NULL, 0, &size);
  lean_object *bytes = lean_alloc_sarray(1, size, size);
  CFStringGetBytes(text, range, kCFStringEncodingUTF8, 0, false, lean_sarray_cptr(bytes), size, NULL);
  CFRelease(text);
  return ok(bytes);
#else
  size_t length = lean_string_size(value) - 1;
  if (length > PTRDIFF_MAX) return failure("Unicode edit text is too large");
  utf8proc_uint8_t *normalized;
  utf8proc_ssize_t size = utf8proc_map((const utf8proc_uint8_t *)lean_string_cstr(value),
      (utf8proc_ssize_t)length, &normalized, UTF8PROC_STABLE | UTF8PROC_COMPAT | UTF8PROC_COMPOSE);
  if (size < 0) return failure(utf8proc_errmsg(size));
  lean_object *bytes = lean_alloc_sarray(1, (size_t)size, (size_t)size);
  if (size > 0) memcpy(lean_sarray_cptr(bytes), normalized, (size_t)size);
  free(normalized);
  return ok(bytes);
#endif
}

// Keep the original inode pinned so its identity cannot be recycled after unlink.
static pthread_once_t identity_once = PTHREAD_ONCE_INIT;
static lean_external_class *identity_class;

static void close_identity(void *data) { close((int)(intptr_t)data); }
static void visit_identity(void *data, b_lean_obj_arg visit) { (void)data; (void)visit; }
static void init_identity(void) {
  identity_class = lean_register_external_class(close_identity, visit_identity);
}
static lean_object *file_identity(int fd) {
  pthread_once(&identity_once, init_identity);
  return lean_alloc_external(identity_class, (void *)(intptr_t)fd);
}
static int identity_fd(b_lean_obj_arg identity) {
  return (int)(intptr_t)lean_get_external_data(identity);
}
static int same_file(const struct stat *a, const struct stat *b) {
  return a->st_dev == b->st_dev && a->st_ino == b->st_ino;
}
static int path_names_file(const char *path, const struct stat *file) {
  struct stat current;
  return stat(path, &current) == 0 && same_file(file, &current);
}

lean_obj_res leanpi_read_regular(b_lean_obj_arg name) {
  const char *path = lean_string_cstr(name);
  int fd = open(path, O_RDONLY | O_CLOEXEC | O_NONBLOCK);
  if (fd < 0) return file_error("Cannot read", path, errno);
  struct stat info;
  int err = EINVAL;
  if (fstat(fd, &info) != 0) { err = errno; goto fail; }
  if (!S_ISREG(info.st_mode) || info.st_size < 0 || (uintmax_t)info.st_size > SIZE_MAX / 2)
    goto fail;
  size_t size = (size_t)info.st_size;
  lean_object *bytes = lean_alloc_sarray(1, size, size);
  for (size_t offset = 0; offset < size;) {
    ssize_t n = read(fd, lean_sarray_cptr(bytes) + offset, size - offset);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) {
      err = n < 0 ? errno : EIO;
      lean_dec(bytes);
      goto fail;
    }
    offset += (size_t)n;
  }
  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, file_identity(fd));
  lean_ctor_set(pair, 1, bytes);
  return ok(pair);
fail:
  close(fd);
  return file_error("Cannot read regular file", path, err);
}

static int write_record(int fd, const char *data, size_t size) {
  ssize_t n;
  do { n = write(fd, data, size); } while (n < 0 && errno == EINTR);
  return n < 0 ? errno : (size_t)n == size ? 0 : EIO;
}

static int sync_file(int fd) {
  int result;
  do { result = fsync(fd); } while (result != 0 && errno == EINTR);
  return result;
}

static int matches_prefix(int fd, b_lean_obj_arg bytes) {
  const uint8_t *data = lean_sarray_cptr(bytes);
  size_t size = lean_sarray_size(bytes);
  uint8_t buf[16384];
  for (size_t offset = 0; offset < size;) {
    size_t count = size - offset < sizeof(buf) ? size - offset : sizeof(buf);
    ssize_t n = pread(fd, buf, count, (off_t)offset);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0 || memcmp(buf, data + offset, (size_t)n) != 0) return 0;
    offset += (size_t)n;
  }
  return 1;
}

lean_obj_res leanpi_create_session(b_lean_obj_arg name, b_lean_obj_arg records) {
  const char *path = lean_string_cstr(name);
  const char *slash = strrchr(path, '/');
  size_t parent_size = slash ? (size_t)(slash - path + 1) : 0;
  char staged[PATH_MAX];
  int length = snprintf(staged, sizeof(staged), "%.*s.leanpi-session-XXXXXX", (int)parent_size, path);
  if (length < 0 || (size_t)length >= sizeof(staged))
    return file_error("Cannot stage session", path, ENAMETOOLONG);
  int fd = mkostemp(staged, O_CLOEXEC);
  if (fd < 0) return file_error("Cannot stage session", path, errno);
  const char *data = (const char *)lean_sarray_cptr(records);
  size_t size = lean_sarray_size(records);
  int err = 0;
  for (size_t offset = 0; offset < size;) {
    const char *newline = memchr(data + offset, '\n', size - offset);
    if (!newline) { err = EINVAL; break; }
    size_t length = (size_t)(newline - (data + offset)) + 1;
    err = write_record(fd, data + offset, length);
    if (err) break;
    offset += length;
  }
  if (!err && sync_file(fd) != 0) err = errno;
#ifdef __APPLE__
  if (!err && renamex_np(staged, path, RENAME_EXCL) != 0) err = errno;
#else
  // Lean links against a glibc baseline that predates the renameat2 wrapper.
  if (!err && syscall(SYS_renameat2, AT_FDCWD, staged, AT_FDCWD, path, RENAME_NOREPLACE) != 0) err = errno;
#endif
  if (!err) return ok(file_identity(fd));
  unlink(staged);
  close(fd);
  return file_error("Cannot write new session", path, err);
}

lean_obj_res leanpi_append_session(b_lean_obj_arg name, b_lean_obj_arg identity,
                                  b_lean_obj_arg record, b_lean_obj_arg header,
                                  b_lean_obj_arg unterminated_size) {
  const char *path = lean_string_cstr(name);
  struct stat original, current;
  int fd = open(path, O_RDWR | O_APPEND | O_CLOEXEC | O_NONBLOCK);
  int err = fd < 0 ? errno : 0;
  if (err == ENOENT || err == ENOTDIR) goto conflict;
  if (err) goto fail;
  if (flock(fd, LOCK_EX) != 0 || fstat(fd, &current) != 0 ||
      fstat(identity_fd(identity), &original) != 0) {
    err = errno;
    goto fail;
  }
  if (!same_file(&current, &original) || current.st_size <= 0 || !path_names_file(path, &current) ||
      !matches_prefix(fd, header))
    goto conflict;
  char last;
  ssize_t n;
  do { n = pread(fd, &last, 1, current.st_size - 1); } while (n < 0 && errno == EINTR);
  if (n != 1) goto conflict;
  const char *data = (const char *)lean_sarray_cptr(record);
  size_t size = lean_sarray_size(record);
  // The caller supplies a leading LF for a valid record that was loaded without one.
  if (last == '\n') {
    if (data[0] == '\n') { data++; size--; }
  } else if (lean_is_scalar(unterminated_size) ||
             (uintmax_t)current.st_size != lean_usize_of_nat(lean_ctor_get(unterminated_size, 0))) {
    goto conflict;
  }
  err = write_record(fd, data, size);
  if (err) goto fail;
  if (!path_names_file(path, &current)) goto conflict;
  close(fd);
  return ok(lean_box(0));
conflict:
  err = ESTALE;
fail:
  if (fd >= 0) close(fd);
  return file_error(err == ESTALE ? "Session changed or moved" : "Cannot append session record", path, err);
}

static int matches_content(int fd, b_lean_obj_arg bytes, const struct stat *before) {
  struct stat end;
  return matches_prefix(fd, bytes) && fstat(fd, &end) == 0 &&
      (uintmax_t)end.st_size == lean_sarray_size(bytes) &&
#ifdef __APPLE__
      end.st_mtimespec.tv_sec == before->st_mtimespec.tv_sec &&
      end.st_mtimespec.tv_nsec == before->st_mtimespec.tv_nsec &&
      end.st_ctimespec.tv_sec == before->st_ctimespec.tv_sec &&
      end.st_ctimespec.tv_nsec == before->st_ctimespec.tv_nsec;
#else
      end.st_mtim.tv_sec == before->st_mtim.tv_sec &&
      end.st_mtim.tv_nsec == before->st_mtim.tv_nsec &&
      end.st_ctim.tv_sec == before->st_ctim.tv_sec &&
      end.st_ctim.tv_nsec == before->st_ctim.tv_nsec;
#endif
}

lean_obj_res leanpi_write_in_place(b_lean_obj_arg name, b_lean_obj_arg content, b_lean_obj_arg snapshot) {
  const char *path = lean_string_cstr(name);
  int editing = !lean_is_scalar(snapshot);
  int flags = O_WRONLY | O_NONBLOCK | O_CLOEXEC | (editing ? 0 : O_CREAT);
  int fd = open(path, flags, 0666);
  int err = fd < 0 ? errno : 0;
  if (fd < 0) {
    if (editing && (err == ENOENT || err == ENOTDIR || err == ELOOP)) err = ESTALE;
    goto fail;
  }
  if (flock(fd, LOCK_EX | LOCK_NB) != 0) {
    err = errno == EWOULDBLOCK ? ESTALE : errno;
    goto fail;
  }
  struct stat info, expected;
  if (fstat(fd, &info) != 0) { err = errno; goto fail; }
  if (!S_ISREG(info.st_mode)) { err = EINVAL; goto fail; }
  if (editing) {
    b_lean_obj_arg pair = lean_ctor_get(snapshot, 0);
    int read_fd = identity_fd(lean_ctor_get(pair, 0));
    if (fstat(read_fd, &expected) != 0 || !same_file(&info, &expected) ||
        !matches_content(read_fd, lean_ctor_get(pair, 1), &info) || !path_names_file(path, &info)) {
      err = ESTALE;
      goto fail;
    }
  }
  if (ftruncate(fd, 0) != 0) { err = errno; goto fail; }
  const uint8_t *data = lean_sarray_cptr(content);
  size_t size = lean_sarray_size(content);
  for (size_t offset = 0; offset < size;) {
    ssize_t n = write(fd, data + offset, size - offset);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) { err = n < 0 ? errno : EIO; goto fail; }
    offset += (size_t)n;
  }
  if (sync_file(fd) != 0) { err = errno; goto fail; }
  if (close(fd) != 0) return file_error("Cannot close written file", path, errno);
  return ok(lean_box(0));
fail:
  if (fd >= 0) close(fd);
  return file_error(err == ESTALE ? "File changed during tool operation" : "Cannot write file", path, err);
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

lean_obj_res leanpi_bash_kill_group(uint32_t pid, uint8_t child_live) {
  if (pid <= 1 || pid > INT_MAX) return failure("Invalid shell process ID");
  int stop_error = 0;
#ifdef __APPLE__
  // Stop the waiting shell before killing its children can wake it up.
  if (kill(-(pid_t)pid, SIGSTOP) != 0 && errno != ESRCH) stop_error = errno;
#endif
  if (kill(-(pid_t)pid, SIGKILL) != 0) {
    int group_error = errno;
    int child_error = child_live && kill((pid_t)pid, SIGKILL) != 0 ? errno : 0;
    if (group_error != ESRCH)
      return file_error("Cannot kill shell process group", "bash", group_error);
    if (child_error && child_error != ESRCH)
      return file_error("Cannot kill shell process", "bash", child_error);
  }
  if (stop_error) return file_error("Cannot stop shell process group", "bash", stop_error);
  return ok(lean_box(0));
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
