#ifndef QCP_STRING_H
#define QCP_STRING_H

/* Contracts used by the verified QCP implementations in
 * ../LLM_bench/Engineering/string/. See README.md for proof interfaces and
 * the trust boundary of automatically discharged safety obligations.
 * These are the existing QCP int/ASCII contracts, not host libc prototypes.
 * The glibc byte/word implementations have separate machine-model contracts.
 */
#include "stddef.h"

/*@ Import Coq Require Import SimpleC.StdLib.string_lib */
/*@ Import Isabelle imports Strategy_string.Stdlib_StringLib */
/*@ Printing Isabelle Name store_string := (Stdlib_StringLib.store_string CharArray.full) */
/*@ Printing Isabelle Name valid_string := Stdlib_StringLib.valid_string */
/*@ Import Lean import SimpleC.stdlib.string_lib */
/*@ Printing Lean Name store_string := SimpleC.stdlib.string_lib.store_string */
/*@ Printing Lean Name valid_string := SimpleC.stdlib.string_lib.valid_string */
/*@ Printing Lean Name all_ascii := SimpleC.stdlib.string_lib.all_ascii */
/*@ Printing Lean Name no_inner_nul := SimpleC.stdlib.string_lib.no_inner_nul */
/*@ Printing Lean Name c_string := SimpleC.stdlib.string_lib.c_string */
/*@ Printing Lean Name string_length := SimpleC.stdlib.string_lib.string_length */
/*@ Printing Lean Name memchr_result := SimpleC.stdlib.string_lib.memchr_result */
/*@ Printing Lean Name strchr_result := SimpleC.stdlib.string_lib.strchr_result */
/*@ Printing Lean Name strcmp_result := SimpleC.stdlib.string_lib.strcmp_result */
/*@ Printing Lean Name strncmp_result := SimpleC.stdlib.string_lib.strncmp_result */
/*@ Printing Lean Name strncpy_content := SimpleC.stdlib.string_lib.strncpy_content */
/*@ Printing Lean Name strncat_result := SimpleC.stdlib.string_lib.strncat_result */
/*@ Printing Lean Name memmove_content := SimpleC.stdlib.string_lib.memmove_content */

/*@ Extern (memmove_content : list Z -> Z -> Z -> Z -> list Z)
               (store_string : Z -> list Z -> Assertion)
               (all_ascii : list Z -> Prop)
               (no_inner_nul : list Z -> Prop)
               (valid_string : list Z -> Prop)
               (c_string : list Z -> list Z)
               (string_length : list Z -> Z)
               (memchr_result : list Z -> Z -> Z -> Z -> Z -> Prop)
               (strchr_result : list Z -> Z -> Z -> Z -> Prop)
               (strcmp_result : list Z -> list Z -> Z -> Prop)
               (strncmp_result : list Z -> list Z -> Z -> Z -> Prop)
               (strncpy_content : list Z -> Z -> list Z -> Prop)
               (strncat_result : list Z -> list Z -> Z -> list Z -> Prop)
 */

/*@ include strategies "string.strategies" */

int strlen(char *s)
/*@ With str
    Require valid_string(str) && string_length(str) < INT_MAX && store_string(s, str)
    Ensure __return == string_length(str) && store_string(s, str)
*/
;

char *memcpy(char *dest, char *src, int n)
/*@ With bytes
    Require all_ascii(bytes) && Zlength(bytes) == n &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) * CharArray::full(src, n, bytes)
    Ensure __return == dest &&
           CharArray::full(dest, n, bytes) * CharArray::full(src, n, bytes)
*/
;

char *memmove(char *dest, char *src, int n)
/*@ With (bytes memory : list Z) (base source destination mode dest0 src0 n0 : Z)
    Require
      dest == dest0 && src == src0 && n == n0 &&
      0 <= n && n < INT_MAX &&
      ((mode == 0 && all_ascii(bytes) && Zlength(bytes) == n &&
        CharArray::undef_full(dest, n) * CharArray::full(src, n, bytes)) ||
       (mode == 1 && all_ascii(memory) &&
        0 <= source && 0 <= destination &&
        source + n <= Zlength(memory) && destination + n <= Zlength(memory) &&
        src == base + source && dest == base + destination &&
        CharArray::full(base, Zlength(memory), memory)))
    Ensure
      __return == dest0 &&
      ((mode == 0 && CharArray::full(dest0, n0, bytes) * CharArray::full(src0, n0, bytes)) ||
       (mode == 1 && CharArray::full(base, Zlength(memory),
          memmove_content(memory, source, destination, n0))))
*/
;

char *memset(char *s, int c, int n)
/*@ Require 0 <= n && n < INT_MAX &&
            0 <= c && c <= 127 &&
            CharArray::undef_full(s, n)
    Ensure __return == s && CharArray::full(s, n, repeat_Z(c, n))
*/
;

char *memchr(char *s, int c, int n)
/*@ With bytes
    Require all_ascii(bytes) && Zlength(bytes) == n &&
            0 <= c && c <= 127 &&
            0 <= n && n < INT_MAX &&
            CharArray::full(s, n, bytes)
    Ensure memchr_result(bytes, c, n, __return, s) &&
           CharArray::full(s, n, bytes)
*/
;

char *strchr(char *s, int c)
/*@ With str
    Require valid_string(str) &&
            0 <= c && c <= 127 &&
            string_length(str) < INT_MAX &&
            store_string(s, str)
    Ensure strchr_result(str, c, __return, s) && store_string(s, str)
*/
;

int strcmp(char *s1, char *s2)
/*@ With str1 str2
    Require valid_string(str1) && valid_string(str2) &&
            string_length(str1) < INT_MAX && string_length(str2) < INT_MAX &&
            store_string(s1, str1) * store_string(s2, str2)
    Ensure strcmp_result(str1, str2, __return) &&
           store_string(s1, str1) * store_string(s2, str2)
*/
;

int strncmp(char *s1, char *s2, int n)
/*@ With str1 str2
    Require valid_string(str1) && valid_string(str2) &&
            0 <= n && n < INT_MAX &&
            string_length(str1) < INT_MAX && string_length(str2) < INT_MAX &&
            store_string(s1, str1) * store_string(s2, str2)
    Ensure strncmp_result(str1, str2, n, __return) &&
           store_string(s1, str1) * store_string(s2, str2)
*/
;

char *strcpy(char *dest, char *src)
/*@ With src_str
    Require valid_string(src_str) &&
            string_length(src_str) < INT_MAX &&
            CharArray::undef_full(dest, string_length(src_str) + 1) *
            store_string(src, src_str)
    Ensure __return == dest &&
           store_string(dest, src_str) * store_string(src, src_str)
*/
;

char *strncpy(char *dest, char *src, int n)
/*@ With src_str
    Require valid_string(src_str) &&
            0 <= n && n < INT_MAX &&
            CharArray::undef_full(dest, n) *
            store_string(src, src_str)
    Ensure exists out,
             strncpy_content(src_str, n, out) &&
             __return == dest &&
             CharArray::full(dest, n, out) * store_string(src, src_str)
*/
;

char *strcat(char *dest, char *src)
/*@ With dst_str src_str
    Require valid_string(dst_str) && valid_string(src_str) &&
            string_length(dst_str) + string_length(src_str) + 1 < INT_MAX &&
            store_string(dest, dst_str) *
            CharArray::undef_seg(dest, string_length(dst_str) + 1,
                                      string_length(dst_str) + string_length(src_str) + 1) *
            store_string(src, src_str)
    Ensure __return == dest &&
           store_string(dest, app(dst_str, src_str)) *
           store_string(src, src_str)
*/
;

char *strncat(char *dest, char *src, int n)
/*@ With dst_str src_str
    Require valid_string(dst_str) && valid_string(src_str) &&
            0 <= n && n < INT_MAX &&
            string_length(dst_str) + n + 1 < INT_MAX &&
            store_string(dest, dst_str) *
            CharArray::undef_seg(dest, string_length(dst_str) + 1,
                                      string_length(dst_str) + n + 1) *
            store_string(src, src_str)
    Ensure exists out,
             strncat_result(dst_str, src_str, n, out) &&
             __return == dest &&
             store_string(dest, out) *
             CharArray::undef_seg(dest, string_length(out) + 1,
                                  string_length(dst_str) + n + 1) *
             store_string(src, src_str)
*/
;

#endif /* QCP_STRING_H */
