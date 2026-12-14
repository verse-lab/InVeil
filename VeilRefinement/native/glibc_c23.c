/* The C23 entry points of glibc >= 2.38 that cvc5's prebuilt static libraries
   (linked into native refinement checkers, see `VeilRefinement.Native`) call,
   forwarded to the classic ones: the Lean toolchain links against its own
   sysroot, whose libc stubs predate them. Linked on Linux only (`lakefile.lean`).

   No libc headers: the toolchain sysroot has none, and glibc >= 2.38 headers
   would map `strtol` and the `scanf` family to the `__isoc23_` names. */

typedef struct _IO_FILE FILE;
typedef __builtin_va_list va_list;

int vfscanf(FILE *, const char *, va_list);
int vscanf(const char *, va_list);
int vsscanf(const char *, const char *, va_list);
long strtol(const char *, char **, int);
unsigned long strtoul(const char *, char **, int);
long long strtoll(const char *, char **, int);
unsigned long long strtoull(const char *, char **, int);

int __isoc23_vfscanf(FILE *f, const char *fmt, va_list ap) { return vfscanf(f, fmt, ap); }
int __isoc23_vscanf(const char *fmt, va_list ap) { return vscanf(fmt, ap); }
int __isoc23_vsscanf(const char *s, const char *fmt, va_list ap) { return vsscanf(s, fmt, ap); }

int __isoc23_fscanf(FILE *f, const char *fmt, ...) {
  va_list ap;
  __builtin_va_start(ap, fmt);
  int r = vfscanf(f, fmt, ap);
  __builtin_va_end(ap);
  return r;
}

int __isoc23_scanf(const char *fmt, ...) {
  va_list ap;
  __builtin_va_start(ap, fmt);
  int r = vscanf(fmt, ap);
  __builtin_va_end(ap);
  return r;
}

int __isoc23_sscanf(const char *s, const char *fmt, ...) {
  va_list ap;
  __builtin_va_start(ap, fmt);
  int r = vsscanf(s, fmt, ap);
  __builtin_va_end(ap);
  return r;
}

long __isoc23_strtol(const char *s, char **end, int base) { return strtol(s, end, base); }
unsigned long __isoc23_strtoul(const char *s, char **end, int base) { return strtoul(s, end, base); }
long long __isoc23_strtoll(const char *s, char **end, int base) { return strtoll(s, end, base); }
unsigned long long __isoc23_strtoull(const char *s, char **end, int base) { return strtoull(s, end, base); }
