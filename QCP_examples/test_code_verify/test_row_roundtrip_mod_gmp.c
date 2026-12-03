/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_array_model */
/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_matrix_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model */
#include "ge_tests.h"
/*@ Import Lean import AUXLib.Prime */
/*@ Printing Lean Name prime := AUXLib.Prime.prime */

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_lib */
/*@ Extern Coq (matrix :: *) */
/*@ Extern Coq
      (rep_matrix : list Z -> Z -> Z -> matrix -> Prop)
      (mat_mod : Z -> Z -> Z -> matrix -> Prop)
      (matrix_eq_on : Z -> Z -> matrix -> matrix -> Prop)
      (prime : Z -> Prop)
      (mod_inverse_spec : Z -> Z -> Z -> Prop)
      (matrix_row_swap : matrix -> Z -> Z -> matrix)
      (matrix_row_scale_mod : Z -> matrix -> Z -> Z -> matrix)
      (matrix_row_elim_mod : Z -> matrix -> Z -> Z -> Z -> matrix)
      (mpz_sizeof : Z)
      (mpz_store : Z -> Z -> Z -> Assertion)
      (mpz_array : Z -> Z -> list Z -> Assertion)
      (mpz_missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
      (mpz_raw_header : Z -> Z -> Assertion)
      (mpz_raw_range : Z -> Z -> Z -> Assertion)
      (store_array_rec : (Z -> Z -> Z -> Assertion) -> Z -> Z -> Z -> list Z -> Assertion)
*/
/*@ include strategies "ge_gmp_array.strategies" */

void free_mpz_struct(mpz_ptr x)
/*@ With size capacity limbs_ptr
    Require x->_mp_size == size && x->_mp_alloc == capacity && x->_mp_d == limbs_ptr
    Ensure emp
*/;


void mpz_clear(mpz_t x)
/*@ With value
    Require store_Z(x, value)
    Ensure exists size capacity limbs_ptr,
      x->_mp_size == size && x->_mp_alloc == capacity && x->_mp_d == limbs_ptr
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
    Ensure 0 <= __return && __return <= 1 &&
           (__return == true => matrix_eq_on(rows, cols, left_matrix, right_matrix)) &&
           (__return == false => !matrix_eq_on(rows, cols, left_matrix, right_matrix)) &&
           rep_matrix(left_entries, rows, cols, left_matrix) &&
           rep_matrix(right_entries, rows, cols, right_matrix) &&
           mpz_array(left, rows * cols, left_entries) *
           mpz_array(right, rows * cols, right_entries)
*/;

void create_inverse_coefficients_gmp(
    mpz_srcptr scale, mpz_srcptr factor, mpz_srcptr p,
    mpz_ptr *inverse_scale, mpz_ptr *inverse_factor)
/*@ With scale_value factor_value modulus
    Require scale != 0 && factor != 0 && p != 0 &&
      inverse_scale != 0 && inverse_factor != 0 &&
      inverse_scale != inverse_factor &&
      prime(modulus) && 0 < scale_value && scale_value < modulus && 0 <= factor_value && factor_value < modulus &&
      store_Z(scale, scale_value) * store_Z(factor, factor_value) * store_Z(p, modulus) *
      undef_data_at(inverse_scale) * undef_data_at(inverse_factor)
    Ensure exists inverse_scale_ptr inverse_factor_ptr inverse_scale_value inverse_factor_value,
      inverse_scale_ptr != 0 && inverse_factor_ptr != 0 &&
      mod_inverse_spec(modulus, scale_value, inverse_scale_value) && 0 <= inverse_scale_value && inverse_scale_value < modulus &&
      0 <= inverse_factor_value && inverse_factor_value < modulus && (factor_value + inverse_factor_value) % modulus == 0 &&
      (factor_value == 0 => inverse_factor_value == 0) && (factor_value != 0 => inverse_factor_value == modulus - factor_value) &&
      store_Z(scale, scale_value) * store_Z(factor, factor_value) * store_Z(p, modulus) *
      data_at(inverse_scale, inverse_scale_ptr) * data_at(inverse_factor, inverse_factor_ptr) *
      store_Z(inverse_scale_ptr, inverse_scale_value) * store_Z(inverse_factor_ptr, inverse_factor_value)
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

void row_swap_mod_gmp(int n, mpz_srcptr p, mpz_ptr aug, int row1, int row2)
/*@ low_level_spec
    With M entries modulus
    Require aug != 0 && 0 <= n && n <= 256 &&
      0 <= n * (n + 1) && n * (n + 1) <= INT_MAX &&
      0 <= row1 && row1 < n && 0 <= row2 && row2 < n &&
      rep_matrix(entries, n, n + 1, M) &&
      store_Z(p, modulus) * mpz_array(aug, n * (n + 1), entries)
    Ensure exists swapped_matrix result_entries,
      swapped_matrix == matrix_row_swap(M, row1, row2) &&
      rep_matrix(result_entries, n, n + 1, swapped_matrix) &&
      store_Z(p, modulus) * mpz_array(aug, n * (n + 1), result_entries)
*/;


void row_scale_mod_gmp(int n, mpz_srcptr p, mpz_ptr aug,
                       int row, mpz_srcptr factor)
/*@ low_level_spec
    With M entries modulus factor_value
    Require aug != 0 && p != 0 && factor != 0 &&
      0 <= n && n <= 256 && modulus > 0 &&
      0 <= n * (n + 1) && n * (n + 1) <= INT_MAX &&
      0 <= row && row < n && 0 <= factor_value && factor_value < modulus &&
      rep_matrix(entries, n, n + 1, M) && mat_mod(modulus, n, n + 1, M) &&
      store_Z(p, modulus) * store_Z(factor, factor_value) * mpz_array(aug, n * (n + 1), entries)
    Ensure exists scaled_matrix result_entries,
      scaled_matrix == matrix_row_scale_mod(modulus, M, row, factor_value) &&
      rep_matrix(result_entries, n, n + 1, scaled_matrix) &&
      mat_mod(modulus, n, n + 1, scaled_matrix) &&
      store_Z(p, modulus) * store_Z(factor, factor_value) * mpz_array(aug, n * (n + 1), result_entries)
*/;


void row_elim_mod_gmp(int n, mpz_srcptr p, mpz_ptr aug,
                      int pivot, int target, mpz_srcptr factor)
/*@ low_level_spec
    With M entries modulus factor_value
    Require aug != 0 && p != 0 && factor != 0 &&
      0 <= n && n <= 256 && modulus > 0 &&
      0 <= n * (n + 1) && n * (n + 1) <= INT_MAX &&
      0 <= pivot && pivot < n && 0 <= target && target < n && pivot != target &&
      0 <= factor_value && factor_value < modulus &&
      rep_matrix(entries, n, n + 1, M) && mat_mod(modulus, n, n + 1, M) &&
      store_Z(p, modulus) * store_Z(factor, factor_value) * mpz_array(aug, n * (n + 1), entries)
    Ensure exists eliminated_matrix result_entries,
      eliminated_matrix == matrix_row_elim_mod(modulus, M, pivot, target, factor_value) &&
      rep_matrix(result_entries, n, n + 1, eliminated_matrix) &&
      mat_mod(modulus, n, n + 1, eliminated_matrix) &&
      store_Z(p, modulus) * store_Z(factor, factor_value) * mpz_array(aug, n * (n + 1), result_entries)
*/;

bool test_row_roundtrip_mod_gmp(int n, mpz_srcptr p, mpz_srcptr aug,
                             int row1, int row2,
                             mpz_srcptr scale, mpz_srcptr factor)
/*@ With original_matrix original_entries modulus scale_value factor_value
    Require
      p != 0 && aug != 0 && scale != 0 && factor != 0 &&
      2 <= n && n <= 256 && prime(modulus) &&
      0 <= row1 && row1 < n && 0 <= row2 && row2 < n && row1 != row2 &&
      0 < scale_value && scale_value < modulus && 0 <= factor_value && factor_value < modulus &&
      0 <= n * (n + 1) && n * (n + 1) <= INT_MAX &&
      n * (n + 1) * mpz_sizeof <= UINT_MAX &&
      rep_matrix(original_entries, n, n + 1, original_matrix) && mat_mod(modulus, n, n + 1, original_matrix) &&
      store_Z(p, modulus) * store_Z(scale, scale_value) * store_Z(factor, factor_value) *
      mpz_array(aug, n * (n + 1), original_entries)
    Ensure exists inverse_scale_value inverse_factor_value
      swapped_matrix scaled_matrix eliminated_matrix
      after_inverse_elimination_matrix after_inverse_scale_matrix restored_matrix,

      mod_inverse_spec(modulus, scale_value, inverse_scale_value) &&
      0 <= inverse_factor_value && inverse_factor_value < modulus &&
      (factor_value + inverse_factor_value) % modulus == 0 &&

      swapped_matrix == matrix_row_swap(original_matrix, row1, row2) &&
      scaled_matrix == matrix_row_scale_mod(modulus, swapped_matrix, row1, scale_value) &&
      eliminated_matrix == matrix_row_elim_mod(modulus, scaled_matrix, row1, row2, factor_value) &&

      after_inverse_elimination_matrix == matrix_row_elim_mod(modulus, eliminated_matrix, row1, row2, inverse_factor_value) &&
      after_inverse_scale_matrix == matrix_row_scale_mod(modulus, after_inverse_elimination_matrix, row1, inverse_scale_value) &&
      restored_matrix == matrix_row_swap(after_inverse_scale_matrix, row1, row2) &&
      
      matrix_eq_on(n, n + 1, restored_matrix, original_matrix) && __return == true &&

      store_Z(p, modulus) * store_Z(scale, scale_value) * store_Z(factor, factor_value) *
      mpz_array(aug, n * (n + 1), original_entries)
*/
{
    mpz_ptr work = copy_matrix_gmp(n, n + 1, aug);
    mpz_ptr inverse_scale;
    mpz_ptr inverse_factor;
    create_inverse_coefficients_gmp(scale, factor, p, &inverse_scale, &inverse_factor);
    /*@ Given inverse_scale_value inverse_factor_value */ /* 取出上面函数Ensure里的exist出的变量 */

    row_swap_mod_gmp(n, p, work, row1, row2);
    /*@ Given swapped_matrix */ /* 直接取出函数Ensure里的exist出的变量，前向三步同理 */
    row_scale_mod_gmp(n, p, work, row1, scale)
      /*@ where(low_level_spec) M = swapped_matrix */;
    /*@ Given scaled_matrix */
    row_elim_mod_gmp(n, p, work, row1, row2, factor)
      /*@ where(low_level_spec) M = scaled_matrix */;
    /*@ Given eliminated_matrix */

    
    row_elim_mod_gmp(n, p, work, row1, row2, inverse_factor)
      /*@ where(low_level_spec) M = eliminated_matrix */;
    /*@ emp which implies exists after_inverse_elimination_matrix,
          after_inverse_elimination_matrix == matrix_row_elim_mod(modulus, eliminated_matrix, row1@pre, row2@pre, inverse_factor_value) && emp */
    /*@ Given after_inverse_elimination_matrix */
    row_scale_mod_gmp(n, p, work, row1, inverse_scale)
      /*@ where(low_level_spec) M = after_inverse_elimination_matrix */;
    /*@ emp which implies exists after_inverse_scale_matrix,
          after_inverse_scale_matrix == matrix_row_scale_mod(modulus, after_inverse_elimination_matrix, row1@pre, inverse_scale_value) && emp */
    /*@ Given after_inverse_scale_matrix */
    row_swap_mod_gmp(n, p, work, row1, row2);
    /*@ emp which implies exists restored_matrix,
          restored_matrix == matrix_row_swap(after_inverse_scale_matrix, row1@pre, row2@pre) && emp */
    /*@ Given restored_matrix */
    
    bool result = matrix_equal_gmp(n, n + 1, work, aug)
      /*@ where left_matrix = restored_matrix */;

    free_matrix_gmp(n, n + 1, work);
    mpz_clear(inverse_factor);
    free_mpz_struct(inverse_factor);
    mpz_clear(inverse_scale);
    free_mpz_struct(inverse_scale);
    return result;
}
