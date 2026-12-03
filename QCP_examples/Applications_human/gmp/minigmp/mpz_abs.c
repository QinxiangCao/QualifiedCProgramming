#include "gmp/minigmp/gmp_def.h"

int gmp_abs(int x)
/*@
  Require INT_MIN < x && x <= INT_MAX
  Ensure __return == Zabs(x)
*/;

void mpz_set(mpz_ptr rop, mpz_srcptr op)
/*@ neq
  With old z
  Require store_Z(rop, old) * store_Z(op, z)
  Ensure store_Z(rop, z) * store_Z(op, z)
*/
/*@ eq
  With z
  Require rop == op && store_Z(op, z)
  Ensure rop == op && store_Z(op, z)
*/;

void mpz_abs(mpz_ptr rop, mpz_srcptr op)
/*@ neq
  With old z
  Require store_Z(rop, old) * store_Z(op, z)
  Ensure store_Z(rop, Zabs(z)) * store_Z(op, z)
*/;

void mpz_abs(mpz_ptr rop, mpz_srcptr op)
/*@ eq
  With z
  Require rop == op && store_Z(op, z)
  Ensure rop == op && store_Z(op, Zabs(z))
*/;

void mpz_abs(mpz_ptr rop, mpz_srcptr op)
/*@ eq */
/*@ neq */
{
  mpz_set(rop, op) /*@ where (eq) z = z $ (eq) eq
                        where (neq) old = old, z = z $ (neq) neq */;
  /*@ Assert
      exists ptr size cap,
        rop == op &&
        rop == rop@pre &&
        op == op@pre &&
        same_sign(z, size) &&
        Zabs(size) <= cap &&
        store(&(rop->_mp_d), ptr) *
        store(&(rop->_mp_size), size) *
        store(&(rop->_mp_alloc), cap) *
        mpd_store_Z_compact(UINT_MOD, ptr, Zabs(z), Zabs(size)) *
        UIntArray::undef_seg(ptr, Zabs(size), cap)
      $ (eq) eq
  */
  /*@ Assert
      exists rptr rsize rcap optr osize ocap,
        rop == rop@pre &&
        op == op@pre &&
        same_sign(z, rsize) &&
        Zabs(rsize) <= rcap &&
        same_sign(z, osize) &&
        Zabs(osize) <= ocap &&
        store(&(rop->_mp_d), rptr) *
        store(&(rop->_mp_size), rsize) *
        store(&(rop->_mp_alloc), rcap) *
        mpd_store_Z_compact(UINT_MOD, rptr, Zabs(z), Zabs(rsize)) *
        UIntArray::undef_seg(rptr, Zabs(rsize), rcap) *
        store(&(op->_mp_d), optr) *
        store(&(op->_mp_size), osize) *
        store(&(op->_mp_alloc), ocap) *
        mpd_store_Z_compact(UINT_MOD, optr, Zabs(z), Zabs(osize)) *
        UIntArray::undef_seg(optr, Zabs(osize), ocap)
      $ (neq) neq
  */
  rop->_mp_size = gmp_abs(rop->_mp_size);
}
