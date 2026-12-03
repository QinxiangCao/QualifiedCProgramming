/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_array_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model */
#include "ge_tests.h"

#ifdef __SIZE_TYPE__
#include <stdlib.h>
#else
typedef unsigned int size_t;
#endif

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.create_matrix_gmp_lib */
/*@ Extern Coq
      (mpz_sizeof : Z)
      (mpz_array : Z -> Z -> list Z -> Assertion)
      (mpz_missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
      (mpz_raw_range : Z -> Z -> Z -> Assertion)
*/
/*@ include strategies "ge_gmp_array.strategies" */

/* Successful allocation is the existing environment boundary. */
void *malloc(size_t size)
/*@ mpz_headers
    Require 0 < mpz_sizeof && 0 < size && size <= UINT_MAX &&
      size % mpz_sizeof == 0 && emp
    Ensure __return != 0 && mpz_raw_range(__return, 0, size / mpz_sizeof)
*/;

void mpz_init(mpz_t x)
/*@ Require undef_data_at(&(x->_mp_alloc)) *
            undef_data_at(&(x->_mp_size)) *
            undef_data_at(&(x->_mp_d))
    Ensure store_Z(x, 0)
*/;

mpz_ptr create_matrix_gmp(int rows, int cols)
/*@ With row_count column_count
    Require rows == row_count && cols == column_count &&
      0 <= rows && rows <= INT_MAX && 0 <= cols && cols <= INT_MAX &&
      rows * cols <= INT_MAX && rows * cols * mpz_sizeof <= UINT_MAX && emp
    Ensure exists entries,
      (row_count * column_count == 0 && __return == 0 ||
       row_count * column_count > 0 && __return != 0) &&
      Zlength(entries) == row_count * column_count &&
      (forall (index : Z), 0 <= index && index < row_count * column_count =>
        Znth(index, entries, 0) == 0) &&
      mpz_array(__return, row_count * column_count, entries)
*/
{
    int count = rows * cols;
    if (count == 0) {
        return 0;
    }

    mpz_ptr matrix = malloc(count * sizeof(*matrix));
    /*@ Inv Assert exists entries,
      rows == row_count && cols == column_count && count == rows * cols &&
      0 < count && count <= INT_MAX && count * mpz_sizeof <= UINT_MAX &&
      matrix != 0 && 0 <= i && i <= count && Zlength(entries) == i &&
      (forall (index : Z), 0 <= index && index < i => Znth(index, entries, 0) == 0) &&
      mpz_array(matrix, i, entries) * mpz_raw_range(matrix, i, count)
    */
    for (int i = 0; i < count; i++) {
        /*@
          0 <= i && i < count && mpz_raw_range(matrix, i, count)
          which implies
          undef_data_at(&((matrix + i)->_mp_alloc)) *
          undef_data_at(&((matrix + i)->_mp_size)) *
          undef_data_at(&((matrix + i)->_mp_d)) * mpz_raw_range(matrix, i + 1, count)
        */
        mpz_init(matrix + i);
    }
    return matrix;
}
