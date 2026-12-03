/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model */
#include "ge_tests.h"
/*@ Import Lean import AUXLib.Prime */
/*@ Printing Lean Name prime := AUXLib.Prime.prime */

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_lib */
/*@ Extern Coq
      (prime : Z -> Prop)
      (mod_inverse_spec : Z -> Z -> Z -> Prop)
*/

mpz_ptr malloc_mpz_struct(void)
/*@ Require emp
    Ensure __return != 0 &&
      undef_data_at(&(__return->_mp_alloc)) *
      undef_data_at(&(__return->_mp_size)) *
      undef_data_at(&(__return->_mp_d))
*/;
void mpz_init(mpz_t x)
/*@ Require
      undef_data_at(&(x->_mp_alloc)) *
      undef_data_at(&(x->_mp_size)) *
      undef_data_at(&(x->_mp_d))
    Ensure store_Z(x, 0)
*/;
void mod_inv_gmp(mpz_ptr result, mpz_srcptr value, mpz_srcptr p)
/*@ low_level_spec
    With old za zp
    Require result != 0 && value != 0 && p != 0 &&
      prime(zp) && 0 < za && za < zp &&
      store_Z(result, old) * store_Z(value, za) * store_Z(p, zp)
    Ensure exists inv,
      mod_inverse_spec(zp, za, inv) &&
      store_Z(result, inv) * store_Z(value, za) * store_Z(p, zp)
*/;
int mpz_sgn(const mpz_t x)
/*@ With z
    Require store_Z(x, z)
    Ensure
      (z > 0 && __return == 1 || z == 0 && __return == 0 ||
       z < 0 && __return == -1) && store_Z(x, z)
*/;
void mpz_set(mpz_t result, const mpz_t value)
/*@ neq
    With old z
    Require store_Z(result, old) * store_Z(value, z)
    Ensure store_Z(result, z) * store_Z(value, z)
*/;
void mpz_sub(mpz_ptr result, mpz_srcptr a, mpz_srcptr b)
/*@ r_eq_a
    With za zb
    Require result == a && store_Z(a, za) * store_Z(b, zb)
    Ensure store_Z(a, za - zb) * store_Z(b, zb)
*/;

void create_inverse_coefficients_gmp(
    mpz_srcptr scale, mpz_srcptr factor, mpz_srcptr p,
    mpz_ptr *inverse_scale, mpz_ptr *inverse_factor)
/*@ With zs zf zp
    Require scale != 0 && factor != 0 && p != 0 &&
      inverse_scale != 0 && inverse_factor != 0 &&
      inverse_scale != inverse_factor &&
      prime(zp) && 0 < zs && zs < zp && 0 <= zf && zf < zp &&
      store_Z(scale, zs) * store_Z(factor, zf) * store_Z(p, zp) *
      undef_data_at(inverse_scale) * undef_data_at(inverse_factor)
    Ensure exists si fi zi zback,
      si != 0 && fi != 0 &&
      mod_inverse_spec(zp, zs, zi) && 0 <= zi && zi < zp &&
      0 <= zback && zback < zp && (zf + zback) % zp == 0 &&
      (zf == 0 => zback == 0) && (zf != 0 => zback == zp - zf) &&
      store_Z(scale, zs) * store_Z(factor, zf) * store_Z(p, zp) *
      data_at(inverse_scale, si) * data_at(inverse_factor, fi) *
      store_Z(si, zi) * store_Z(fi, zback)
*/
{
    mpz_ptr scale_result = malloc_mpz_struct();
    mpz_ptr factor_result = malloc_mpz_struct();
    mpz_init(scale_result);
    mpz_init(factor_result);
    mod_inv_gmp(scale_result, scale, p);
    if (mpz_sgn(factor) != 0) {
        mpz_set(factor_result, p);
        mpz_sub(factor_result, factor_result, factor);
    }
    *inverse_scale = scale_result;
    *inverse_factor = factor_result;
}
