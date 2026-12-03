/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_array_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model */
#include "ge_tests.h"

#ifdef __SIZE_TYPE__
#include <stdlib.h>
#else
void free(void *ptr);
#endif

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.free_matrix_gmp_lib */
/*@ Extern Coq
      (mpz_sizeof : Z)
      (mpz_store : Z -> Z -> Z -> Assertion)
      (mpz_array : Z -> Z -> list Z -> Assertion)
      (mpz_missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
      (mpz_raw_range : Z -> Z -> Z -> Assertion)
      (store_array_rec : (Z -> Z -> Z -> Assertion) -> Z -> Z -> Z -> list Z -> Assertion)
*/
/*@ include strategies "ge_gmp_array.strategies" */

void free(void *ptr)
/*@ mpz_headers
    With count
    Require ptr != 0 && 0 < count && mpz_raw_range(ptr, 0, count)
    Ensure emp
*/;

void mpz_clear(mpz_t x)
/*@ With z
    Require store_Z(x, z)
    Ensure exists size cap ptr,
      x->_mp_size == size && x->_mp_alloc == cap && x->_mp_d == ptr
*/;

void free_matrix_gmp(int rows, int cols, mpz_ptr matrix)
/*@ With (l : list Z)
    Require
      0 <= rows && rows <= INT_MAX && 0 <= cols && cols <= INT_MAX &&
      rows * cols <= INT_MAX && rows * cols * mpz_sizeof <= UINT_MAX &&
      (rows * cols > 0 => matrix != 0) &&
      mpz_array(matrix, rows * cols, l)
    Ensure emp
*/
{
    int count = rows * cols;
    if (count == 0) {
        return;
    }
    /* Cleared headers form the prefix; initialized objects remain in the suffix. */
    /*@ Inv Assert
      exists w,
      rows == rows@pre && cols == cols@pre && matrix == matrix@pre &&
      0 < count && count <= INT_MAX && matrix != 0 &&
      0 <= i && i <= count &&
      mpz_raw_range(matrix, 0, i) *
      store_array_rec(mpz_store, matrix, i, count, w)
    */
    for (int i = 0; i < count; i++) {
        /*@ Given w */
        /*@
          0 <= i && i < count && store_array_rec(mpz_store, matrix, i, count, w)
          which implies
          store_Z(pointer_offset(matrix, i, struct __mpz_struct), Znth(0, w, 0)) *
          store_array_rec(mpz_store, matrix, i + 1, count, sublist(1, count - i, w))
        */
        mpz_clear(matrix + i);
    }
    free(matrix);
}
