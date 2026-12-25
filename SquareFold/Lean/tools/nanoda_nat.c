/* Lossless on-disk representation of large natural numbers. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

#ifndef RESTORE
#define LEAN_USE_GMP
#include <lean/lean_gmp.h>

/* Called only on naturals >= 2^512. Small values use Lean's own repr. */
lean_obj_res square_store_nat(b_lean_obj_arg n) {
    if (lean_is_scalar(n) || !lean_is_mpz(n)) abort();
    mpz_t z;
    mpz_init(z);
    lean_extract_mpz_value(n, z);
    if (mpz_sgn(z) <= 0) abort();
    char *buf = malloc(mpz_sizeinbase(z, 16) + 3);
    if (!buf) abort();
    memcpy(buf, "0x", 2);
    mpz_get_str(buf + 2, 16, z);
    lean_object *s = lean_mk_string(buf);
    mpz_clear(z);
    free(buf);
    return s;
}
#else
/* Restore Lean's decimal NDJSON before the original Nanoda parser. */
int main(void) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    mpz_t z;
    mpz_init(z);
    const char tag[] = ",\"natVal\":\"0x";
    while ((len = getline(&line, &cap, stdin)) >= 0) {
        if (!len || line[len - 1] != '\n') return 2;
        char *p = !strncmp(line, "{\"ie\":", 6) ? strstr(line, tag) : NULL;
        if (!p) {
            if (fwrite(line, 1, (size_t)len, stdout) != (size_t)len) return 3;
            continue;
        }
        if (line + 6 + strspn(line + 6, "0123456789") != p || p == line + 6)
            return 4;
        char *s = p + strlen(tag);
        size_t n = strspn(s, "0123456789abcdef");
        if (n < 129 || *s == '0' || strcmp(s + n, "\"}\n")) return 5;
        s[n] = '\0';
        if (mpz_set_str(z, s, 16)) return 6;
        if (printf("%.*s", (int)(s - 2 - line), line) < 0 ||
            !mpz_out_str(stdout, 10, z) || fputs("\"}\n", stdout) == EOF)
            return 7;
    }
    mpz_clear(z);
    free(line);
    return !feof(stdin) || ferror(stdin) || fflush(stdout) || ferror(stdout);
}
#endif
