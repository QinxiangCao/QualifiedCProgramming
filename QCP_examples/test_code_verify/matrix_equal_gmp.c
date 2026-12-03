/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_array_model */
/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_matrix_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model */
#include "ge_tests.h"

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.matrix_equal_gmp_lib */
/*@ Extern Coq (matrix :: *) */
/*@ Extern Coq
      (rep_matrix : list Z -> Z -> Z -> matrix -> Prop)
      (matrix_eq_on : Z -> Z -> matrix -> matrix -> Prop)
      (mpz_sizeof : Z)
      (mpz_store : Z -> Z -> Z -> Assertion)
      (mpz_array : Z -> Z -> list Z -> Assertion)
      (mpz_missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 */
/*@ include strategies "ge_gmp_array.strategies" */

int mpz_cmp(const mpz_t left, const mpz_t right)
/*@ With zl zr
    Require store_Z(left, zl) * store_Z(right, zr)
    Ensure (zl < zr && __return < 0 ||
            zl == zr && __return == 0 ||
            zl > zr && __return > 0) &&
           store_Z(left, zl) * store_Z(right, zr)
*/;

bool matrix_equal_gmp(int rows, int cols, mpz_srcptr left, mpz_srcptr right)
/*@ With (left_entries : list Z) (right_entries : list Z)
         (left_matrix : matrix) (right_matrix : matrix)
    Require 0 <= rows && rows <= INT_MAX &&
            0 <= cols && cols <= INT_MAX &&
            rows * cols <= INT_MAX &&
            rows * cols * mpz_sizeof <= UINT_MAX &&
            (rows * cols > 0 => left != 0) &&
            (rows * cols > 0 => right != 0) &&
            rep_matrix(left_entries, rows, cols, left_matrix) &&
            rep_matrix(right_entries, rows, cols, right_matrix) &&
            mpz_array(left, rows * cols, left_entries) *
            mpz_array(right, rows * cols, right_entries)
    Ensure (__return == true && matrix_eq_on(rows, cols, left_matrix, right_matrix) ||
            __return == false && !matrix_eq_on(rows, cols, left_matrix, right_matrix)) &&
           rep_matrix(left_entries, rows, cols, left_matrix) &&
           rep_matrix(right_entries, rows, cols, right_matrix) &&
           mpz_array(left, rows * cols, left_entries) *
           mpz_array(right, rows * cols, right_entries)
*/
{
    int count = rows * cols;
    /*@ Inv Assert
          rows == rows@pre && cols == cols@pre &&
          left == left@pre && right == right@pre &&
          count == rows * cols && 0 <= i && i <= count &&
          count <= INT_MAX && count * mpz_sizeof <= UINT_MAX &&
          (count > 0 => left != 0) && (count > 0 => right != 0) &&
          sublist(0, i, left_entries) == sublist(0, i, right_entries) &&
          rep_matrix(left_entries, rows, cols, left_matrix) &&
          rep_matrix(right_entries, rows, cols, right_matrix) &&
          mpz_array(left, count, left_entries) * mpz_array(right, count, right_entries)
    */
    for (int i = 0; i < count; i++) {
        if (mpz_cmp(left + i, right + i) != 0) {
            return false;
        }
    }
    return true;
}
