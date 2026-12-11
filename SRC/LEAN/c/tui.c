#ifdef __linux__
#define _XOPEN_SOURCE 700
#endif

#include <lean/lean.h>
#include <locale.h>
#include <pthread.h>
#include <signal.h>
#include <sys/ioctl.h>
#include <unistd.h>
#include <wchar.h>

static struct sigaction old_winch;
static volatile sig_atomic_t resized;

static void on_winch(int signal) {
  (void)signal;
  resized = 1;
}

lean_obj_res leanpi_tui_watch_resize(lean_obj_arg unit) {
  (void)unit;
  struct sigaction action = {.sa_handler = on_winch};
  sigemptyset(&action.sa_mask);
  resized = 1;
  if (sigaction(SIGWINCH, &action, &old_winch) != 0)
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Could not watch terminal resize")));
  return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res leanpi_tui_unwatch_resize(lean_obj_arg unit) {
  (void)unit;
  sigaction(SIGWINCH, &old_winch, NULL);
  return lean_io_result_mk_ok(lean_box(0));
}

uint32_t leanpi_tui_geometry(uint8_t force) {
  if (!resized && !force) return 0;
  resized = 0;
  struct winsize size = {0};
  if (ioctl(STDIN_FILENO, TIOCGWINSZ, &size) != 0) return 0;
  return ((uint32_t)size.ws_row << 16) | size.ws_col;
}

static pthread_once_t width_once = PTHREAD_ONCE_INIT;
static locale_t utf8_locale;

static void init_width(void) {
  utf8_locale = newlocale(LC_CTYPE_MASK, "en_US.UTF-8", (locale_t)0);
  if (!utf8_locale) utf8_locale = newlocale(LC_CTYPE_MASK, "C.UTF-8", (locale_t)0);
}

uint32_t leanpi_tui_width(uint32_t point) {
  pthread_once(&width_once, init_width);
  if (!utf8_locale) return 1;
  locale_t old = uselocale(utf8_locale);
  int width = wcwidth((wchar_t)point);
  uselocale(old);
  return width < 0 ? 1 : (uint32_t)width;
}
