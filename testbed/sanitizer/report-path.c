/* SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Preloaded into the processes of a test-bed node (testbed/lab.py): makes both sanitizers of a
 * program built with AddressSanitizer and UBSan write their reports where the node keeps them.
 *
 * With GCC the two are separate libraries that export the same function,
 * __sanitizer_set_report_path(), each for the reports of its own. The dynamic linker resolves
 * their calls of it to the copy of the library that comes first, libasan, so UBSan's log_path
 * goes to AddressSanitizer and UBSan writes to standard error, which Pacemaker's subdaemons send to /dev/null.
 * This calls the function of each library by itself, once both have started.
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stddef.h>

static void
set_path(const char *library, const char *path)
{
    /* only a library that the program has loaded: no other program is changed */
    void *handle = dlopen(library, RTLD_NOW | RTLD_NOLOAD);
    void (*set)(const char *) = NULL;

    if (handle != NULL) {
        *(void **) &set = dlsym(handle, "__sanitizer_set_report_path");
    }
    if (set != NULL) {
        set(path);
    }
}

__attribute__((constructor)) static void
set_report_paths(void)
{
    set_path("libasan.so.8", "/var/log/sanitizer/asan");
    set_path("libubsan.so.1", "/var/log/sanitizer/ubsan");
}
