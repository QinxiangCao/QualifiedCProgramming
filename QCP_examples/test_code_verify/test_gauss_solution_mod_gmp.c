/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_ownership_model */
/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_matrix_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model SimpleC.EE.test_code_verify.gmp_ownership_model */
#include "ge_tests.h"
/*@ Import Lean import AUXLib.Prime */
/*@ Printing Lean Name prime := AUXLib.Prime.prime */

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_lib */
/*@ Extern Coq (matrix :: *) (vector :: *) */
/*@ Extern Coq
      (rep_matrix : list Z -> Z -> Z -> matrix -> Prop)
      (rep_vector : list Z -> Z -> vector -> Prop)
      (prime : Z -> Prop)
      (mat_mod : Z -> Z -> Z -> matrix -> Prop)
      (gauss_success : Z -> Z -> matrix -> vector -> Prop)
      (aug_solution_mod : Z -> Z -> matrix -> vector -> Prop)
      (mpz_sizeof : Z)
      (mpz_array : Z -> Z -> list Z -> Assertion)
      (mpz_missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 */
/*@ include strategies "ge_gmp_array.strategies" */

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
*/;
mpz_ptr copy_matrix_gmp(int rows, int cols, mpz_srcptr source)
/*@ With source_entries row_count column_count source_ptr
    Require
      rows == row_count && cols == column_count && source == source_ptr &&
      0 <= rows && rows <= INT_MAX && 0 <= cols && cols <= INT_MAX &&
      rows * cols <= INT_MAX && rows * cols * mpz_sizeof <= UINT_MAX &&
      (rows * cols > 0 => source != 0) &&
      mpz_array(source, rows * cols, source_entries)
    Ensure
      (row_count * column_count == 0 && __return == 0 ||
       row_count * column_count > 0 && __return != 0) &&
      mpz_array(source_ptr, row_count * column_count, source_entries) *
      mpz_array(__return, row_count * column_count, source_entries)
*/;
void free_matrix_gmp(int rows, int cols, mpz_ptr matrix)
/*@ With (entries : list Z)
    Require
      0 <= rows && rows <= INT_MAX && 0 <= cols && cols <= INT_MAX &&
      rows * cols <= INT_MAX && rows * cols * mpz_sizeof <= UINT_MAX &&
      (rows * cols > 0 => matrix != 0) &&
      mpz_array(matrix, rows * cols, entries)
    Ensure emp
*/;

bool check_solution_mod_gmp(int n, mpz_srcptr p, mpz_srcptr aug, mpz_srcptr x)
/*@ With (M0 : matrix) (solution : vector)
         (l : list Z) (solution_entries : list Z) zp
    Require p != 0 && 0 < zp && 0 <= n && n <= 256 &&
      (n > 0 => aug != 0) && (n > 0 => x != 0) &&
      n * (n + 1) <= INT_MAX && n * (n + 1) * mpz_sizeof <= UINT_MAX &&
      n * mpz_sizeof <= UINT_MAX &&
      rep_matrix(l, n, n + 1, M0) &&
      mat_mod(zp, n, n + 1, M0) &&
      rep_vector(solution_entries, n, solution) &&
      store_Z(p, zp) * mpz_array(aug, n * (n + 1), l) *
      mpz_array(x, n, solution_entries)
    Ensure (__return == true && aug_solution_mod(zp, n, M0, solution) ||
            __return == false && !aug_solution_mod(zp, n, M0, solution)) &&
      rep_matrix(l, n, n + 1, M0) &&
      mat_mod(zp, n, n + 1, M0) &&
      rep_vector(solution_entries, n, solution) &&
      store_Z(p, zp) * mpz_array(aug, n * (n + 1), l) *
      mpz_array(x, n, solution_entries)
*/;
int gauss_solve_mod_gmp(int n, mpz_srcptr p, mpz_ptr aug, mpz_ptr x)
/*@ low_level_spec
    With M0 l lx zp
    Require aug != 0 && x != 0 && p != 0 && aug != x &&
      0 <= n && n <= 256 && 2 <= zp && prime(zp) &&
      0 <= n * (n + 1) && n * (n + 1) <= INT_MAX &&
      Zlength(lx) == n && rep_matrix(l, n, n + 1, M0) &&
      mat_mod(zp, n, n + 1, M0) &&
      store_Z(p, zp) * mpz_array(aug, n * (n + 1), l) * mpz_array(x, n, lx)
    Ensure exists M2 l2 lx2 X,
      rep_matrix(l2, n, n + 1, M2) &&
      store_Z(p, zp) * mpz_array(aug, n * (n + 1), l2) * mpz_array(x, n, lx2) &&
      ((__return == 1 && rep_vector(lx2, n, X) && gauss_success(zp, n, M0, X)) ||
       __return == 0)
*/;

bool test_gauss_solution_mod_gmp(int n, mpz_srcptr p, mpz_srcptr aug)
/*@ With M0 l zp
    Require p != 0 && aug != 0 &&
      0 <= n && n <= 256 && 2 <= zp && prime(zp) &&
      0 <= n * (n + 1) && n * (n + 1) <= INT_MAX &&
      n * (n + 1) * mpz_sizeof <= UINT_MAX &&
      n * mpz_sizeof <= UINT_MAX &&
      rep_matrix(l, n, n + 1, M0) && mat_mod(zp, n, n + 1, M0) &&
      store_Z(p, zp) * mpz_array(aug, n * (n + 1), l)
    Ensure (__return == false ||
            (__return == true && exists X, gauss_success(zp, n, M0, X))) &&
      store_Z(p, zp) * mpz_array(aug, n * (n + 1), l)
*/
{
    if (n == 0) {
        return true;
    }

    mpz_ptr work = copy_matrix_gmp(n, n + 1, aug);
    mpz_ptr x = create_matrix_gmp(n, 1);
    /*@ exists entries, mpz_array(x, n * 1, entries)
        which implies exists entries, mpz_array(x, n, entries) */

    bool result = false;
    if (gauss_solve_mod_gmp(n, p, work, x) /*@ where (low_level_spec) M0 = M0 */ != 0) {
        result = check_solution_mod_gmp(n, p, aug, x) /*@ where M0 = M0 */;
    }

    /*@ exists entries, mpz_array(x, n, entries)
        which implies exists entries, mpz_array(x, n * 1, entries) */
    free_matrix_gmp(n, 1, x);
    free_matrix_gmp(n, n + 1, work);
    return result;
}
