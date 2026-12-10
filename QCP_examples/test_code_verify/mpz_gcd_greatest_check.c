/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model */
/* Check that a common divisor is at most gcd(a,b), for (a,b) != (0,0). */
#include "../Applications_human/gmp/minigmp/gmp_def.h"

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.mpz_gcd_greatest_check_lib */
/*@ Extern Coq (Z::divide : Z -> Z -> Prop) */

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

void mpz_init(mpz_ptr x)
/*@ Require undef_data_at(&(x->_mp_alloc)) *
            undef_data_at(&(x->_mp_size)) *
            undef_data_at(&(x->_mp_d))
    Ensure store_Z(x, 0)
*/;

void mpz_clear(mpz_ptr x)
/*@ With value
    Require store_Z(x, value)
    Ensure exists size cap ptr,
      x->_mp_size == size && x->_mp_alloc == cap && x->_mp_d == ptr
*/;

void mpz_gcd(mpz_ptr g, mpz_srcptr a, mpz_srcptr b)
/*@ With old za zb
    Require store_Z(g, old) * store_Z(a, za) * store_Z(b, zb)
    Ensure store_Z(g, Zgcd(za, zb)) * store_Z(a, za) * store_Z(b, zb)
*/;

int mpz_cmp(mpz_srcptr a, mpz_srcptr b)
/*@ With za zb
    Require store_Z(a, za) * store_Z(b, zb)
    Ensure (za > zb && __return == 1 ||
            za == zb && __return == 0 ||
            za < zb && __return == -1) &&
           store_Z(a, za) * store_Z(b, zb)
*/;

int mpz_gcd_greatest_check(mpz_srcptr a, mpz_srcptr b, mpz_srcptr d)
/*@ With A B D
    Require (A != 0 || B != 0) && Z::divide(D, A) && Z::divide(D, B) &&
            store_Z(a, A) * store_Z(b, B) * store_Z(d, D)
    Ensure __return == 1 && D <= Zgcd(A, B) &&
           store_Z(a, A) * store_Z(b, B) * store_Z(d, D)
*/
{
  mpz_ptr g = malloc_mpz_struct();
  int comparison;
  mpz_init(g);
  mpz_gcd(g, a, b);
  /*@ Assert
        a == a@pre && b == b@pre && d == d@pre &&
        D <= Zgcd(A, B) &&
        has_permission(&comparison) *
        store_Z(g, Zgcd(A, B)) *
        store_Z(a, A) * store_Z(b, B) * store_Z(d, D)
  */
  comparison = mpz_cmp(d, g);
  mpz_clear(g);
  free_mpz_struct(g);
  return comparison <= 0;
}
