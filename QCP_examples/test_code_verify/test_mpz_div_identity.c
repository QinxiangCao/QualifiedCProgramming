/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model */
/*@ Import Lean import SimpleC.EE.test_code_verify.di_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.di_model */
/*@ Printing Lean Name Z::b2z := Bool.toInt */
/*@ Printing Lean Name Z::eqb := BEq.beq */
/* A property test over caller-supplied Mini-GMP integers.
 * Division and remainder use truncation toward zero.
 */
#include "../Applications_human/gmp/minigmp/gmp_def.h"

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.di_lib */
/*@ Extern Coq (Z::b2z : bool -> Z) (Z::eqb : Z -> Z -> bool) */

enum mpz_div_round_mode { GMP_DIV_FLOOR, GMP_DIV_CEIL, GMP_DIV_TRUNC };

mpz_ptr malloc_mpz_struct()
/*@ Require emp
    Ensure __return != 0 &&
      undef_data_at(&(__return->_mp_alloc)) *
      undef_data_at(&(__return->_mp_size)) *
      undef_data_at(&(__return->_mp_d))
*/;
void free_mpz_struct(mpz_ptr x)
/*@ With size cap ptr
    Require x->_mp_size == size && x->_mp_alloc == cap && x->_mp_d == ptr
    Ensure emp
*/;
void mpz_init(mpz_t x)
/*@ Require undef_data_at(&(x->_mp_alloc)) *
            undef_data_at(&(x->_mp_size)) * undef_data_at(&(x->_mp_d))
    Ensure store_Z(x, 0)
*/;
void mpz_clear(mpz_t x)
/*@ With value
    Require store_Z(x, value)
    Ensure exists size cap ptr,
      x->_mp_size == size && x->_mp_alloc == cap && x->_mp_d == ptr
*/;
void mpz_set(mpz_t result, const mpz_t value)
/*@ With old input_value
    Require store_Z(result, old) * store_Z(value, input_value)
    Ensure store_Z(result, input_value) * store_Z(value, input_value)
*/;
void mpz_mul(mpz_ptr result, mpz_srcptr left, mpz_srcptr right)
/*@ neq
    With old left_value right_value
    Require store_Z(result, old) * store_Z(left, left_value) * store_Z(right, right_value)
    Ensure store_Z(result, left_value * right_value) *
      store_Z(left, left_value) * store_Z(right, right_value)
*/;
void mpz_add(mpz_ptr result, mpz_srcptr left, mpz_srcptr right)
/*@ r_eq_a
    With left_value right_value
    Require result == left && store_Z(left, left_value) * store_Z(right, right_value)
    Ensure store_Z(left, left_value + right_value) * store_Z(right, right_value)
*/;
int mpz_cmp(mpz_srcptr left, mpz_srcptr right)
/*@ neq
    With left_value right_value
    Require store_Z(left, left_value) * store_Z(right, right_value)
    Ensure (left_value > right_value && __return == 1 ||
            left_value == right_value && __return == 0 ||
            left_value < right_value && __return == -1) &&
      store_Z(left, left_value) * store_Z(right, right_value)
*/;
int mpz_div_qr(mpz_ptr q, mpz_ptr r, mpz_srcptr a, mpz_srcptr b,
               enum mpz_div_round_mode mode)
/*@ nonalias
    With q0 r0 a0 b0 mode0 old_q old_r input_a input_b
    Require q == q0 && r == r0 && a == a0 && b == b0 && mode == mode0 &&
      input_b != 0 && mode0 == GMP_DIV_TRUNC &&
      store_Z(a0, input_a) * store_Z(b0, input_b) *
      optional_store_Z(q0, old_q) * optional_store_Z(r0, old_r)
    Ensure exists qv rv,
      mpz_div_qr_math(mode0, input_a, input_b, qv, rv) &&
      0 <= __return && __return <= 1 && mpz_div_qr_ret_ok(__return, rv) &&
      store_Z(a0, input_a) * store_Z(b0, input_b) *
      optional_store_Z(q0, qv) * optional_store_Z(r0, rv)
*/;
void mpz_tdiv_r(mpz_ptr r, mpz_srcptr a, mpz_srcptr b)
/*@ r_eq_n
    With input_a input_b
    Require r == a && a != 0 && input_b != 0 &&
      store_Z(a, input_a) * store_Z(b, input_b)
    Ensure exists qv rv,
      r == a && input_b != 0 && input_a == qv * input_b + rv &&
      Zabs(rv) < Zabs(input_b) && (rv == 0 || same_sign(rv, input_a)) &&
      store_Z(a, rv) * store_Z(b, input_b)
*/;

/* Check arbitrary candidate values; no correctness of q or r is assumed. */
int check_mpz_div_identity(mpz_srcptr a, mpz_srcptr b,
                          mpz_srcptr q, mpz_srcptr r)
/*@ With A B Q R
    Require store_Z(a, A) * store_Z(b, B) * store_Z(q, Q) * store_Z(r, R)
    Ensure __return == Z::b2z(Z::eqb(A, B * Q + R)) &&
      store_Z(a, A) * store_Z(b, B) * store_Z(q, Q) * store_Z(r, R)
*/
{
    mpz_ptr reconstructed;
    int ok;
    reconstructed = malloc_mpz_struct();
    mpz_init(reconstructed);
    mpz_mul(reconstructed, b, q);
    mpz_add(reconstructed, reconstructed, r);
    ok = mpz_cmp(reconstructed, a) == 0;
    mpz_clear(reconstructed);
    free_mpz_struct(reconstructed);
    return ok;
}

/* One test invocation. The caller supplies initialized, disjoint a and b,
 * with b nonzero. Both inputs are preserved. No random generator is needed
 * inside this function; an external fuzzer may supply its inputs.
 */
int test_mpz_div_identity(mpz_srcptr a, mpz_srcptr b)
/*@ With A B
    Require B != 0 && store_Z(a, A) * store_Z(b, B)
    Ensure __return == 1 && A == B * (A / B) + A % B &&
      store_Z(a, A) * store_Z(b, B)
*/
{
    mpz_ptr q, r;
    int ok;
    q = malloc_mpz_struct();
    r = malloc_mpz_struct();
    mpz_init(q);
    mpz_init(r);
    /*@ emp which implies optional_store_Z(0, 0) */
    mpz_div_qr(q, 0, a, b, GMP_DIV_TRUNC) /*@ where old_r = 0 */;
    mpz_set(r, a);
    mpz_tdiv_r(r, r, b);
    ok = check_mpz_div_identity(a, b, q, r);
    mpz_clear(r);
    mpz_clear(q);
    free_mpz_struct(r);
    free_mpz_struct(q);
    return ok;
}
