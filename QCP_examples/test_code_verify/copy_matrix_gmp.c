/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_array_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model */
#include "ge_tests.h"

#ifdef __SIZE_TYPE__
#include <stdlib.h>
#else
typedef unsigned int size_t;
#endif

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.copy_matrix_gmp_lib */
/*@ Extern Coq
      (mpz_sizeof : Z)
      (mpz_store : Z -> Z -> Z -> Assertion)
      (mpz_array : Z -> Z -> list Z -> Assertion)
      (mpz_missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
      (mpz_raw_range : Z -> Z -> Z -> Assertion)
      (store_array_rec : (Z -> Z -> Z -> Assertion) -> Z -> Z -> Z -> list Z -> Assertion)
*/
/*@ include strategies "ge_gmp_array.strategies" */

/* Successful allocation is the existing environment boundary. */
void *malloc(size_t size)
/*@ mpz_headers
    Require 0 < size && size <= UINT_MAX && size % mpz_sizeof == 0 && emp
    Ensure __return != 0 && mpz_raw_range(__return, 0, size / mpz_sizeof)
*/;

void mpz_init_set(mpz_t r, const mpz_t x)
/*@ With z
    Require
      undef_data_at(&(r->_mp_alloc)) *
      undef_data_at(&(r->_mp_size)) *
      undef_data_at(&(r->_mp_d)) *
      store_Z(x, z)
    Ensure store_Z(r, z) * store_Z(x, z)
*/;

mpz_ptr copy_matrix_gmp(int rows, int cols, mpz_srcptr source)
/*@ With l r c s
    Require
      rows == r && cols == c && source == s &&
      0 <= rows && rows <= INT_MAX && 0 <= cols && cols <= INT_MAX &&
      rows * cols <= INT_MAX && rows * cols * mpz_sizeof <= UINT_MAX &&
      (rows * cols == 0 || source != 0) &&
      mpz_array(source, rows * cols, l)
    Ensure
      (r * c == 0 && __return == 0 ||
       r * c > 0 && __return != 0) &&
      mpz_array(s, r * c, l) *
      mpz_array(__return, r * c, l)
*/
{
    int count = rows * cols;
    if (count == 0) {
        return 0;
    }

    mpz_ptr destination = malloc(count * sizeof(*destination));
    /*@ Inv Assert
      rows == r && cols == c && source == s &&
      count == rows * cols && 0 < count && count <= INT_MAX &&
      0 <= i && i <= count && destination != 0 && source != 0 &&
      mpz_array(source, count, l) *
      store_array_rec(mpz_store, destination, 0, i, sublist(0, i, l)) *
      mpz_raw_range(destination, i, count)
    */
    for (int i = 0; i < count; i++) {
        /*@
          0 <= i && i < count && mpz_raw_range(destination, i, count)
          which implies
          undef_data_at(&((destination + i)->_mp_alloc)) *
          undef_data_at(&((destination + i)->_mp_size)) *
          undef_data_at(&((destination + i)->_mp_d)) *
          mpz_raw_range(destination, i + 1, count)
        */
        mpz_init_set(destination + i, source + i);
    }
    return destination;
}
