/*@ Import Lean import SimpleC.EE.test_code_verify.gmp_model */
/*@ Import Lean open SimpleC.EE.test_code_verify.gmp_model */
/* Client check using the repository Mini-GMP contracts. */
#include "../Applications_human/gmp/minigmp/gmp_def.h"

/*@ Import Coq Require Import SimpleC.EE.test_code_verify.mpz_gcd_divides_check_lib */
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
      Require x->_mp_size == size &&
              x->_mp_alloc == cap &&
              x->_mp_d == ptr
      Ensure emp
    */;

void mpz_init(mpz_t x)
/*@
  Require
    undef_data_at(&(x->_mp_alloc)) *
    undef_data_at(&(x->_mp_size)) *
    undef_data_at(&(x->_mp_d))
  Ensure
    store_Z(x, 0)
*/;

void mpz_clear (mpz_t r)
/*@
  With
    n
  Require
    store_Z(r, n)
  Ensure
    exists size cap ptr,
      r -> _mp_size == size && r -> _mp_alloc == cap && r -> _mp_d == ptr
*/;

void mpz_set(mpz_t rop, const mpz_t op)
/*@
  With old z
  Require store_Z(rop, old) * store_Z(op, z)
  Ensure store_Z(rop, z) * store_Z(op, z)
*/;

void
mpz_gcd (mpz_ptr g, mpz_srcptr u, mpz_srcptr v)
/*@
  With
    old zu zv
  Require
    store_Z(g, old) * store_Z(u, zu) * store_Z(v, zv)
  Ensure
    store_Z(g, Zgcd(zu, zv)) * store_Z(u, zu) * store_Z(v, zv)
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

int mpz_gcd_divides_check(mpz_srcptr a, mpz_srcptr b)
/*@ With A B
    Require store_Z(a, A) * store_Z(b, B)
    Ensure __return == 1 &&
           Z::divide(Zgcd(A, B), A) && Z::divide(Zgcd(A, B), B) &&
           store_Z(a, A) * store_Z(b, B)
*/
{
  mpz_ptr c, ra, rb;
  int ok;
  c = malloc_mpz_struct();
  ra = malloc_mpz_struct();
  rb = malloc_mpz_struct();
  mpz_init(c);
  mpz_init(ra);
  mpz_init(rb);
  mpz_set(ra, a);
  mpz_set(rb, b);
  mpz_gcd(c, ra, rb);
  if (c->_mp_size == 0)
    {
      /*@ Assert
          exists pa pb ca cb,
            a == a@pre && b == b@pre &&
            0 <= ca && 0 <= cb &&
            ra->_mp_size == 0 && ra->_mp_alloc == ca && ra->_mp_d == pa &&
            rb->_mp_size == 0 && rb->_mp_alloc == cb && rb->_mp_d == pb &&
            has_permission(&ok) *
            store_Z(a, A) * store_Z(b, B) * store_Z(c, Zgcd(A, B)) *
            mpd_store_Z_compact(UINT_MOD, pa, 0, 0) * UIntArray::undef_seg(pa, 0, ca) *
            mpd_store_Z_compact(UINT_MOD, pb, 0, 0) * UIntArray::undef_seg(pb, 0, cb)
      */
      ok = ra->_mp_size == 0 && rb->_mp_size == 0;
    }
  else
    {
      mpz_tdiv_r(ra, ra, c);
      mpz_tdiv_r(rb, rb, c);
      /*@ Assert
          exists pa pb ca cb,
            a == a@pre && b == b@pre &&
            0 <= ca && 0 <= cb &&
            ra->_mp_size == 0 && ra->_mp_alloc == ca && ra->_mp_d == pa &&
            rb->_mp_size == 0 && rb->_mp_alloc == cb && rb->_mp_d == pb &&
            has_permission(&ok) *
            store_Z(a, A) * store_Z(b, B) * store_Z(c, Zgcd(A, B)) *
            mpd_store_Z_compact(UINT_MOD, pa, 0, 0) * UIntArray::undef_seg(pa, 0, ca) *
            mpd_store_Z_compact(UINT_MOD, pb, 0, 0) * UIntArray::undef_seg(pb, 0, cb)
      */
      ok = ra->_mp_size == 0 && rb->_mp_size == 0;
    }
  /*@ Assert
      a == a@pre && b == b@pre && ok == 1 &&
      store_Z(a, A) * store_Z(b, B) *
      store_Z(ra, 0) * store_Z(rb, 0) * store_Z(c, Zgcd(A, B))
  */
  mpz_clear(rb);
  mpz_clear(ra);
  mpz_clear(c);
  free_mpz_struct(rb);
  free_mpz_struct(ra);
  free_mpz_struct(c);
  return ok;
}
