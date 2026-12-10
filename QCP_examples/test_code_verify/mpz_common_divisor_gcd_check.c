/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model */
/* Check that any common divisor of a and b divides gcd(a,b). */
#include "../Applications_human/gmp/minigmp/gmp_def.h"

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.mpz_common_divisor_gcd_check_lib */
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

void
mpz_tdiv_r(mpz_ptr r, mpz_srcptr n, mpz_srcptr d)
/*@
  With zn zd
  Require
    r == n &&
    n != 0 &&
    zd != 0 &&
    store_Z(n, zn) * store_Z(d, zd)
  Ensure exists qv rv,
    r == n &&
    zd != 0 &&
    zn == qv * zd + rv &&
    Zabs(rv) < Zabs(zd) &&
    (rv == 0 || same_sign(rv, zn)) &&
    store_Z(n, rv) * store_Z(d, zd)
*/;

int mpz_common_divisor_gcd_check(mpz_srcptr a, mpz_srcptr b, mpz_srcptr d)
/*@ With A B D
    Require Z::divide(D, A) && Z::divide(D, B) &&
            store_Z(a, A) * store_Z(b, B) * store_Z(d, D)
    Ensure __return == 1 && Z::divide(D, Zgcd(A, B)) &&
           store_Z(a, A) * store_Z(b, B) * store_Z(d, D)
*/
{
  mpz_ptr g = malloc_mpz_struct();
  int ok;
  mpz_init(g);
  mpz_gcd(g, a, b);
  if (d->_mp_size != 0)
    mpz_tdiv_r(g, g, d);
  /*@ Assert exists limbs capacity,
        a == a@pre && b == b@pre && d == d@pre &&
        Z::divide(D, Zgcd(A, B)) && 0 <= capacity &&
        g->_mp_size == 0 && g->_mp_alloc == capacity && g->_mp_d == limbs &&
        has_permission(&ok) *
        store_Z(a, A) * store_Z(b, B) * store_Z(d, D) *
        mpd_store_Z_compact(UINT_MOD, limbs, 0, 0) *
        UIntArray::undef_seg(limbs, 0, capacity)
  */
  ok = g->_mp_size == 0;
  /*@ Assert a == a@pre && b == b@pre && d == d@pre && ok == 1 &&
        Z::divide(D, Zgcd(A, B)) &&
        store_Z(a, A) * store_Z(b, B) * store_Z(d, D) * store_Z(g, 0)
  */
  mpz_clear(g);
  free_mpz_struct(g);
  return ok;
}
