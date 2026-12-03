/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_header_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_header_model */
/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_array_model */
/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_matrix_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model */
#include "ge_tests.h"

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.check_solution_mod_gmp_lib */
/*@ Extern Coq (matrix :: *) (vector :: *) */
/*@ Extern Coq
      (rep_matrix : list Z -> Z -> Z -> matrix -> Prop)
      (rep_vector : list Z -> Z -> vector -> Prop)
      (mat_mod : Z -> Z -> Z -> matrix -> Prop)
      (aug_solution_mod : Z -> Z -> matrix -> vector -> Prop)
      (vector_as_col : vector -> matrix)
      (dot_prod : matrix -> matrix -> Z -> Z -> Z -> Z)
      (aug_linear_lhs : matrix -> vector -> Z -> Z -> Z)
      (mod_norm_spec : Z -> Z -> Z -> Prop)
      (mpz_sizeof : Z)
      (mpz_store : Z -> Z -> Z -> Assertion)
      (mpz_array : Z -> Z -> list Z -> Assertion)
      (mpz_missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 */
/*@ include strategies "ge_gmp_array.strategies" */

void mpz_init(mpz_t x)
/*@ Require undef_data_at(&(x->_mp_alloc)) *
            undef_data_at(&(x->_mp_size)) *
            undef_data_at(&(x->_mp_d))
    Ensure store_Z(x, 0)
*/;
void mpz_clear(mpz_t x)
/*@ With value
    Require store_Z(x, value)
    Ensure exists size capacity limbs_ptr,
      x->_mp_size == size && x->_mp_alloc == capacity && x->_mp_d == limbs_ptr
*/;
void mpz_set_ui(mpz_t result, unsigned long value)
/*@ With old value_value
    Require value == value_value && 0 <= value_value && store_Z(result, old)
    Ensure store_Z(result, value_value)
*/;
void mpz_mul(mpz_ptr result, mpz_srcptr a, mpz_srcptr b)
/*@ With old left_value right_value
    Require store_Z(result, old) * store_Z(a, left_value) * store_Z(b, right_value)
    Ensure store_Z(result, left_value * right_value) *
      store_Z(a, left_value) * store_Z(b, right_value)
*/;
void mpz_add(mpz_ptr result, mpz_srcptr a, mpz_srcptr b)
/*@ r_eq_a
    With left_value right_value
    Require result == a && store_Z(a, left_value) * store_Z(b, right_value)
    Ensure store_Z(a, left_value + right_value) * store_Z(b, right_value)
*/;
int mpz_cmp(const mpz_t a, const mpz_t b)
/*@ neq
    With left_value right_value
    Require store_Z(a, left_value) * store_Z(b, right_value)
    Ensure (left_value > right_value && __return == 1 ||
            left_value == right_value && __return == 0 ||
            left_value < right_value && __return == -1) &&
           store_Z(a, left_value) * store_Z(b, right_value)
*/;
void mod_norm_gmp(mpz_ptr result, mpz_srcptr value, mpz_srcptr p)
/*@ low_level_spec
    With old input_value modulus
    Require result != 0 && modulus > 0 &&
      store_Z(result, old) * store_Z(value, input_value) * store_Z(p, modulus)
    Ensure exists normalized_value, mod_norm_spec(modulus, input_value, normalized_value) &&
      store_Z(result, normalized_value) * store_Z(value, input_value) * store_Z(p, modulus)
*/;

bool check_solution_mod_gmp(int n, mpz_srcptr p, mpz_srcptr aug, mpz_srcptr x)
/*@ With (original_matrix : matrix) (solution : vector)
         (original_entries : list Z) (solution_entries : list Z) modulus
    Require p != 0 && 0 < modulus && 0 <= n && n <= 256 &&
      (n > 0 => aug != 0) && (n > 0 => x != 0) &&
      n * (n + 1) <= INT_MAX && n * (n + 1) * mpz_sizeof <= UINT_MAX &&
      n * mpz_sizeof <= UINT_MAX &&
      rep_matrix(original_entries, n, n + 1, original_matrix) &&
      mat_mod(modulus, n, n + 1, original_matrix) &&
      rep_vector(solution_entries, n, solution) &&
      store_Z(p, modulus) * mpz_array(aug, n * (n + 1), original_entries) *
      mpz_array(x, n, solution_entries)
    Ensure (__return == true && aug_solution_mod(modulus, n, original_matrix, solution) ||
            __return == false && !aug_solution_mod(modulus, n, original_matrix, solution)) &&
      rep_matrix(original_entries, n, n + 1, original_matrix) &&
      mat_mod(modulus, n, n + 1, original_matrix) &&
      rep_vector(solution_entries, n, solution) &&
      store_Z(p, modulus) * mpz_array(aug, n * (n + 1), original_entries) *
      mpz_array(x, n, solution_entries)
*/
{
    int cols = n + 1;
    __mpz_struct sum;
    __mpz_struct product;
    __mpz_struct residue;
    mpz_init(&sum);
    mpz_init(&product);
    mpz_init(&residue);
    bool result = true;

    /*@ Inv Assert
        exists sum_value product_value residue_value,
          n == n@pre && p == p@pre && aug == aug@pre && x == x@pre &&
          0 <= n && n <= 256 && cols == n + 1 && 0 <= i && i <= n &&
          p != 0 && 0 < modulus && (n > 0 => aug != 0) && (n > 0 => x != 0) &&
          n * cols <= INT_MAX && n * cols * mpz_sizeof <= UINT_MAX &&
          n * mpz_sizeof <= UINT_MAX &&
          rep_matrix(original_entries, n, cols, original_matrix) &&
          mat_mod(modulus, n, cols, original_matrix) &&
          rep_vector(solution_entries, n, solution) &&
          ((result == true && (forall (row : Z), 0 <= row && row < i =>
              mod_norm_spec(modulus, aug_linear_lhs(original_matrix, solution, row, n),
                Znth(row * cols + n, original_entries, 0)))) ||
           (result == false && (exists (row : Z), 0 <= row && row < i &&
              !mod_norm_spec(modulus, aug_linear_lhs(original_matrix, solution, row, n),
                Znth(row * cols + n, original_entries, 0))))) &&
          store_Z(p, modulus) * mpz_array(aug, n * cols, original_entries) *
          mpz_array(x, n, solution_entries) * store_Z(&sum, sum_value) *
          store_Z(&product, product_value) * store_Z(&residue, residue_value)
    */
    for (int i = 0; i < n && result; i++) {
        mpz_set_ui(&sum, 0);
        /*@ Inv Assert
            exists product_value residue_value,
              n == n@pre && p == p@pre && aug == aug@pre && x == x@pre &&
              0 <= n && n <= 256 && cols == n + 1 &&
              p != 0 && aug != 0 && x != 0 && 0 < modulus &&
              n * cols <= INT_MAX && n * cols * mpz_sizeof <= UINT_MAX &&
              n * mpz_sizeof <= UINT_MAX &&
              0 <= i && i < n && 0 <= j && j <= n &&
              0 <= i * cols + j && i * cols + j < n * cols &&
              0 <= i * cols + n && i * cols + n < n * cols && result == true &&
              rep_matrix(original_entries, n, cols, original_matrix) &&
              mat_mod(modulus, n, cols, original_matrix) &&
              rep_vector(solution_entries, n, solution) &&
              (forall (row : Z), 0 <= row && row < i =>
                mod_norm_spec(modulus, aug_linear_lhs(original_matrix, solution, row, n),
                  Znth(row * cols + n, original_entries, 0))) &&
              store_Z(p, modulus) * mpz_array(aug, n * cols, original_entries) *
              mpz_array(x, n, solution_entries) *
              store_Z(&sum, dot_prod(original_matrix, vector_as_col(solution), i, 0, j)) *
              store_Z(&product, product_value) * store_Z(&residue, residue_value)
        */
        for (int j = 0; j < n; j++) {
            mpz_mul(&product, aug + i * cols + j, x + j);
            mpz_add(&sum, &sum, &product);
        }
        mod_norm_gmp(&residue, &sum, p);
        if (mpz_cmp(&residue, aug + i * cols + n) != 0) {
            result = false;
        }
    }

    mpz_clear(&residue);
    mpz_clear(&product);
    mpz_clear(&sum);
    return result;
}
