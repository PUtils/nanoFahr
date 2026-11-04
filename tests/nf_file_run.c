/* Reads one vector per line: max_code max_mem max_io max_caps allow_modules allow_hex file_hex, with "-"
   for no bytes. Prints the parse code. If the file was accepted it adds the image fields,
   the grant code, the table in hex or "-" if refused, and the memory in hex or "-" if none.
   ref/main.ml --file prints the same line from the specification. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_file.h"

#define MAX_LINE (4 << 20)
static char line[MAX_LINE];
static char allow_hex[MAX_LINE];
static char file_hex[MAX_LINE];

static int hex_value(char c)
{
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    return -1;
}

/* Exactly n bytes, so an access one past the end is out of bounds for ASan. */
static uint8_t *from_hex(const char *hex, uint64_t *n)
{
    size_t chars = strcmp(hex, "-") == 0 ? 0 : strlen(hex);
    size_t i;
    uint8_t *b = malloc(chars / 2 + (chars == 0));
    if (b == NULL) {
        exit(2);
    }
    for (i = 0; i < chars / 2; i = i + 1) {
        int hi = hex_value(hex[2 * i]);
        int lo = hex_value(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) {
            exit(2);
        }
        b[i] = (uint8_t)(hi * 16 + lo);
    }
    *n = (uint64_t)(chars / 2);
    return b;
}

static void print_hex(const uint8_t *b, uint64_t n)
{
    uint64_t i;
    if (n == 0) {
        printf("-");
    }
    for (i = 0; i < n; i = i + 1) {
        printf("%02x", b[i]);
    }
}

int main(void)
{
    while (fgets(line, MAX_LINE, stdin) != NULL) {
        unsigned long long mc;
        unsigned long long mm;
        unsigned long long mi;
        unsigned long long mk;
        unsigned long long ao;
        nf_limits lim;
        nf_image img;
        uint64_t len;
        uint64_t table_len;
        uint8_t *file;
        uint8_t *allow;
        int r;
        if (sscanf(line, "%llu %llu %llu %llu %llu %s %s", &mc, &mm, &mi, &mk, &ao, allow_hex, file_hex) != 7) {
            fprintf(stderr, "bad vector: %s", line);
            return 2;
        }
        lim.max_code = mc;
        lim.max_mem = mm;
        lim.max_io = mi;
        lim.max_caps = mk;
        lim.allow_modules = ao;
        file = from_hex(file_hex, &len);
        allow = from_hex(allow_hex, &table_len);
        r = nf_parse(file, len, &lim, &img);
        printf("%d", r);
        if (r == NF_FILE_OK) {
            uint8_t *granted = malloc((size_t)table_len + (table_len == 0));
            uint8_t *mem = malloc((size_t)img.mem_size + (img.mem_size == 0));
            int g;
            if (granted == NULL || mem == NULL) {
                return 2;
            }
            printf(" %llu %llu %llu %llu %llu %llu %llu %llu", (unsigned long long)img.code_len,
                   (unsigned long long)img.mem_size, (unsigned long long)img.io_cap,
                   (unsigned long long)img.cap_count, (unsigned long long)img.data_len,
                   (unsigned long long)img.code_off, (unsigned long long)img.data_off,
                   (unsigned long long)img.modules);
            g = nf_grant(file, &img, allow, granted, table_len);
            printf(" %d ", g);
            if (g == NF_FILE_OK) {
                print_hex(granted, table_len);
            } else {
                printf("-");
            }
            printf(" ");
            nf_init_mem(file, &img, mem);
            print_hex(mem, img.mem_size);
            free(granted);
            free(mem);
        }
        printf("\n");
        free(file);
        free(allow);
    }
    return 0;
}
