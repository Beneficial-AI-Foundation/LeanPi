#include <lean/lean.h>
#include <curl/curl.h>
lean_obj_res leanpi_curl_version(lean_obj_arg u) {
  return lean_io_result_mk_ok(lean_mk_string(curl_version()));
}
