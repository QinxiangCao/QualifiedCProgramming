#include "gmp/minigmp/gmp_def.h"
/*@ include strategies "mpz_div_qr.strategies" */
/*@ include strategies "mpz_tdiv_r_read0.strategies" */

/*@ Extern Coq (optional_q_undef : Z -> Z -> Assertion)
               (optional_q_full : Z -> Z -> list Z -> Assertion) */

enum mpz_div_round_mode { GMP_DIV_FLOOR, GMP_DIV_CEIL, GMP_DIV_TRUNC };

int gmp_abs(int x)
/*@
  Require INT_MIN < x && x <= INT_MAX
  Ensure __return == Zabs(x)
*/;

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

void mpz_init2(mpz_ptr x, unsigned long long bits)
/*@
  With alloc
  Require
    bits == alloc * 32 &&
    alloc > 0 &&
    alloc <= INT_MAX &&
    undef_data_at(&(x->_mp_alloc)) *
    undef_data_at(&(x->_mp_size)) *
    undef_data_at(&(x->_mp_d))
  Ensure exists ptr,
    ptr != 0 &&
    x->_mp_alloc == alloc &&
    x->_mp_size == 0 &&
    x->_mp_d == ptr &&
    UIntArray::undef_full(ptr, alloc)
*/;

void mpz_init_set(mpz_ptr r, mpz_srcptr x)
/*@
  With z
  Require
    undef_data_at(&(r->_mp_alloc)) *
    undef_data_at(&(r->_mp_size)) *
    undef_data_at(&(r->_mp_d)) *
    store_Z(x, z)
  Ensure
    store_Z(r, z) * store_Z(x, z)
*/;

void mpz_clear (mpz_ptr r)
/*@
  With
    n
  Require
    store_Z(r, n)
  Ensure
    exists size cap ptr,
      r -> _mp_size == size && r -> _mp_alloc == cap && r -> _mp_d == ptr
*/;

void
mpz_swap (mpz_ptr u, mpz_ptr v)
/*@ plain
  With
    n m
  Require
    store_Z(u, n) * store_Z(v, m)
  Ensure
    store_Z(u, m) * store_Z(v, n)
*/
;
void mpz_swap (mpz_ptr u, mpz_ptr v)
/*@ u_read0
  With
    n m
  Require
    store_Z_read0(u, n) * store_Z(v, m)
  Ensure
    store_Z(u, m) * store_Z_read0(v, n)
*/;

void mpz_set(mpz_ptr rop, mpz_srcptr op)
/*@ neq
  With old z
  Require store_Z(rop, old) * store_Z(op, z)
  Ensure store_Z(rop, z) * store_Z(op, z)
*/
;
void mpz_set(mpz_ptr rop, mpz_srcptr op)
/*@ eq
  With z
  Require rop == op && store_Z(op, z)
  Ensure rop == op && store_Z(op, z)
*/;

void mpz_set_ui(mpz_ptr r, unsigned long x)
/*@
  With old x0
  Require x == x0 && 0 <= x0 && store_Z(r, old)
  Ensure store_Z(r, x0)
*/;

void mpz_set_si(mpz_ptr r, long x)
/*@
  With old x0
  Require x == x0 && store_Z(r, old)
  Ensure store_Z(r, x0)
*/;

void mpz_add(mpz_ptr r, mpz_srcptr a, mpz_srcptr b)
/*@ nonalias
  With n m l
  Require
    store_Z(a, n) * store_Z(b, m) * store_Z(r, l)
  Ensure
    store_Z(a, n) * store_Z(b, m) * store_Z(r, n + m)
*/;

void mpz_add(mpz_ptr r, mpz_srcptr a, mpz_srcptr b)
/*@ r_eq_a
  With
    za zb
  Require
    r == a && store_Z(a, za) * store_Z(b, zb)
  Ensure
    store_Z(a, za + zb) * store_Z(b, zb)
*/;

void mpz_sub(mpz_ptr r, mpz_srcptr a, mpz_srcptr b)
/*@ nonalias
  With n m l
  Require
    store_Z(a, n) * store_Z(b, m) * store_Z(r, l)
  Ensure
    store_Z(a, n) * store_Z(b, m) * store_Z(r, n - m)
*/;

void mpz_sub(mpz_ptr r, mpz_srcptr a, mpz_srcptr b)
/*@ r_eq_a
  With
    za zb
  Require
    r == a && store_Z(a, za) * store_Z(b, zb)
  Ensure
    store_Z(a, za - zb) * store_Z(b, zb)
*/;

void mpz_add_ui(mpz_ptr r, mpz_srcptr a, unsigned long b)
/*@ r_eq_a
  With za b0
  Require r == a && b == b0 && 0 <= b0 && store_Z(a, za)
  Ensure store_Z(a, za + b0)
*/;

void mpz_sub_ui(mpz_ptr r, mpz_srcptr a, unsigned long b)
/*@ r_eq_a
  With za b0
  Require r == a && b == b0 && 0 <= b0 && store_Z(a, za)
  Ensure store_Z(a, za - b0)
*/;

int mpn_normalized_size(unsigned int *xp, int n)
/*@ plain
  With val
  Require
    0 <= n &&
    mpd_store_Z(UINT_MOD, xp, val, n)
  Ensure
    0 <= __return && __return <= n &&
    mpd_store_Z_compact(UINT_MOD, xp, val, __return) *
    UIntArray::undef_seg(xp, __return, n)
*/
;
int mpn_normalized_size(unsigned int *xp, int n)
/*@ read0
  With val
  Require
    n > 0 &&
    mpd_store_Z(UINT_MOD, xp, val, n)
  Ensure
    0 <= __return && __return <= n &&
    mpd_store_Z_compact_read0(xp, val, __return) *
    UIntArray::undef_seg(xp, Zmax(__return, 1), n)
*/;

void mpn_div_qr(unsigned int *qp, unsigned int *np,
                int nn, unsigned int *dp, int dn)
/*@
  With qp0 np0 dp0 nn0 dn0 l_np d_orig
  Require qp0 == qp && np0 == np && dp0 == dp &&
          nn0 == nn && dn0 == dn &&
          dn > 0 && dn <= nn && nn <= INT_MAX &&
          Zlength(l_np) == nn &&
          list_within_bound(UINT_MOD, l_np) &&
          optional_q_undef(qp, nn - dn + 1) *
          UIntArray::full(np, nn, l_np) *
          mpd_store_Z_compact(UINT_MOD, dp, d_orig, dn)
  Ensure exists l_q l_rem l_tail qv rv,
          Zlength(l_q) == nn0 - dn0 + 1 &&
          Zlength(l_rem) == dn0 &&
          Zlength(l_tail) == nn0 - dn0 &&
          list_within_bound(UINT_MOD, l_q) &&
          list_within_bound(UINT_MOD, l_rem) &&
          list_within_bound(UINT_MOD, l_tail) &&
          list_to_Z(UINT_MOD, l_q) == qv &&
          list_to_Z(UINT_MOD, l_rem) == rv &&
          list_to_Z(UINT_MOD, l_np) == qv * d_orig + rv &&
          0 <= rv && rv < d_orig &&
          optional_q_full(qp0, nn0 - dn0 + 1, l_q) *
          UIntArray::seg(np0, 0, dn0, l_rem) *
          UIntArray::seg(np0, dn0, nn0, l_tail) *
          mpd_store_Z_compact(UINT_MOD, dp0, d_orig, dn0)
*/;

/* Allows q or r to be zero. Returns 1 iff remainder is non-zero. */
int
mpz_div_qr(mpz_ptr q, mpz_ptr r,
           mpz_srcptr n, mpz_srcptr d, enum mpz_div_round_mode mode)
/*@ nonalias
  With q0 r0 n0 d0 mode0 old_q old_r zn zd
  Require
    q == q0 &&
    r == r0 &&
    n == n0 &&
    d == d0 &&
    mode == mode0 &&
    zd != 0 &&
    mode0 == GMP_DIV_TRUNC &&
    store_Z(n0, zn) * store_Z(d0, zd) *
    optional_store_Z(q0, old_q) *
    optional_store_Z(r0, old_r)
  Ensure exists qv rv,
    mpz_div_qr_math(mode0, zn, zd, qv, rv) &&
    0 <= __return && __return <= 1 &&
    mpz_div_qr_ret_ok(__return, rv) &&
    store_Z(n0, zn) * store_Z(d0, zd) *
    optional_store_Z(q0, qv) *
    optional_store_Z(r0, rv)
*/
;

int
mpz_div_qr(mpz_ptr q, mpz_ptr r,
           mpz_srcptr n, mpz_srcptr d, enum mpz_div_round_mode mode)
/*@ r_eq_n
  With q0 r0 n0 d0 mode0 old_q zn zd
  Require
    q == q0 &&
    r == r0 &&
    n == n0 &&
    d == d0 &&
    mode == mode0 &&
    r0 == n0 &&
    n0 != 0 &&
    zd != 0 &&
    mode0 == GMP_DIV_TRUNC &&
    store_Z(n0, zn) * store_Z(d0, zd) *
    optional_store_Z(q0, old_q)
  Ensure exists qv rv,
    r0 == n0 &&
    mpz_div_qr_math(mode0, zn, zd, qv, rv) &&
    0 <= __return && __return <= 1 &&
    mpz_div_qr_ret_ok(__return, rv) &&
    store_Z(n0, rv) * store_Z(d0, zd) *
    optional_store_Z(q0, qv)
*/
;
int mpz_div_qr(mpz_ptr q, mpz_ptr r,
               mpz_srcptr n, mpz_srcptr d, enum mpz_div_round_mode mode)
/*@ r_eq_n_read0
  With q0 r0 n0 d0 mode0 old_q zn zd
  Require
    q == q0 &&
    r == r0 &&
    n == n0 &&
    d == d0 &&
    mode == mode0 &&
    r0 == n0 &&
    n0 != 0 &&
    zn != 0 &&
    zd != 0 &&
    mode0 == GMP_DIV_TRUNC &&
    store_Z(n0, zn) * store_Z(d0, zd) *
    optional_store_Z(q0, old_q)
  Ensure exists qv rv,
    r0 == n0 &&
    mpz_div_qr_math(mode0, zn, zd, qv, rv) &&
    0 <= __return && __return <= 1 &&
    mpz_div_qr_ret_ok(__return, rv) &&
    store_Z_read0(n0, rv) * store_Z(d0, zd) *
    optional_store_Z(q0, qv)
*/
;

int
mpz_div_qr(mpz_ptr q, mpz_ptr r,
           mpz_srcptr n, mpz_srcptr d, enum mpz_div_round_mode mode)

/*@ nonalias */
/*@ r_eq_n */
/*@ r_eq_n_read0 */
{
  int ns;
  int ds;
  int nn;
  int dn;
  int qs;

  /*@ Assert
      q == q0 && r == r0 && n == n0 &&
      d == d0 && mode == mode0 &&
      zd != 0 && mode == GMP_DIV_TRUNC &&
      store_Z(n, zn) *
      store_Z(d, zd) *
      optional_store_Z(q, old_q) *
      optional_store_Z(r, old_r) *
      has_permission(&qs) *
      has_permission(&dn) *
      has_permission(&nn) *
      has_permission(&ds) *
      has_permission(&ns)
      $ (nonalias) nonalias
  */
  /*@ Assert
      q == q0 && r == r0 && n == n0 &&
      d == d0 && mode == mode0 &&
      r == n && n != 0 && zd != 0 && mode == GMP_DIV_TRUNC &&
      store_Z(n, zn) *
      store_Z(d, zd) *
      optional_store_Z(q, old_q) *
      has_permission(&qs) *
      has_permission(&dn) *
      has_permission(&nn) *
      has_permission(&ds) *
	      has_permission(&ns)
	      $ (r_eq_n) r_eq_n
	  */
      /*@ Assert
      q == q0 && r == r0 && n == n0 &&
      d == d0 && mode == mode0 &&
      r == n && n != 0 && zn != 0 &&
      zd != 0 && mode == GMP_DIV_TRUNC &&
      store_Z(n, zn) *
      store_Z(d, zd) *
      optional_store_Z(q, old_q) *
      has_permission(&qs) *
      has_permission(&dn) *
      has_permission(&nn) *
      has_permission(&ds) *
	      has_permission(&ns)
	      $ (r_eq_n_read0) r_eq_n_read0
	  */

	  ns = n->_mp_size;
  ds = d->_mp_size;

  /*@
    is_compact_Z(UINT_MOD, Zabs(zn), Zabs(ns)) &&
    is_compact_Z(UINT_MOD, Zabs(zd), Zabs(ds))
    $ (nonalias) nonalias
  */
  /*@
    is_compact_Z(UINT_MOD, Zabs(zn), Zabs(ns)) &&
    is_compact_Z(UINT_MOD, Zabs(zd), Zabs(ds))
    $ (r_eq_n) r_eq_n
  */
      /*@
    is_compact_Z(UINT_MOD, Zabs(zn), Zabs(ns)) &&
    is_compact_Z(UINT_MOD, Zabs(zd), Zabs(ds))
    $ (r_eq_n_read0) r_eq_n_read0
  */

  if (ns == 0)
    {
      if (q)
        q->_mp_size = 0;

      if (r)
        r->_mp_size = 0;

      return 0;
    }

  nn = gmp_abs(ns);
  dn = gmp_abs(ds);

  qs = ds ^ ns;

  if (nn < dn)
    {
      if (mode == GMP_DIV_CEIL && qs >= 0)
        {
          /*@ Branch clear all */
          /* q = 1, r = n - d */
          if (r)
            mpz_sub(r, n, d)
              /*@ where (nonalias) n = zn, m = zd, l = old_r $ (nonalias) nonalias
                  where (r_eq_a) za = zn, zb = zd $ (r_eq_n) r_eq_n
            where (r_eq_a) za = zn, zb = zd $ (r_eq_n_read0) r_eq_n_read0 */;

          if (q)
            mpz_set_ui(q, 1)
              /*@ where old = old_q, x0 = 1 $ (nonalias) nonalias
                  where old = old_q, x0 = 1 $ (r_eq_n) r_eq_n
            where old = old_q, x0 = 1 $ (r_eq_n_read0) r_eq_n_read0 */;
        }
      else if (mode == GMP_DIV_FLOOR && qs < 0)
        {
          /*@ Branch clear all */
          /* q = -1, r = n + d */
          if (r)
            mpz_add(r, n, d)
              /*@ where (nonalias) n = zn, m = zd, l = old_r $ (nonalias) nonalias
                  where (r_eq_a) za = zn, zb = zd $ (r_eq_n) r_eq_n
            where (r_eq_a) za = zn, zb = zd $ (r_eq_n_read0) r_eq_n_read0 */;

          if (q)
            mpz_set_si(q, -1)
              /*@ where old = old_q, x0 = -1 $ (nonalias) nonalias
                  where old = old_q, x0 = -1 $ (r_eq_n) r_eq_n
            where old = old_q, x0 = -1 $ (r_eq_n_read0) r_eq_n_read0 */;
        }
      else
	        {
          /* q = 0, r = d */
          if (r)
            mpz_set(r, n)
              /*@ where (neq) old = old_r, z = zn $ (nonalias) nonalias
		                  where (eq) z = zn $ (r_eq_n) r_eq_n
            where (eq) z = zn $ (r_eq_n_read0) r_eq_n_read0 */;

          if (q)
            q->_mp_size = 0;
        }

      return 1;
    }
  else
    {
      unsigned int *np;
      unsigned int *qp;
      int qn;
      int rn;
      mpz_ptr tq;
      mpz_ptr tr;

      tr = malloc_mpz_struct();
      mpz_init_set(tr, n)
        /*@ where z = zn $ (nonalias) nonalias
            where z = zn $ (r_eq_n) r_eq_n
            where z = zn $ (r_eq_n_read0) r_eq_n_read0 */;
      np = tr->_mp_d;

      qn = nn - dn + 1;

      /*@ Destruct $ (nonalias) nonalias with
          nonalias_q: q != 0;
          nonalias_noq: q == 0
      */
      /*@ Destruct $ (r_eq_n) r_eq_n with
          r_eq_n_q: q != 0;
          r_eq_n_noq: q == 0
      */
      /*@ Destruct $ (r_eq_n_read0) r_eq_n_read0 with
          r_eq_n_read0_q: q != 0;
          r_eq_n_read0_noq: q == 0
      */
      if (q)
        {
          tq = malloc_mpz_struct();
          mpz_init2(tq, ((unsigned long long) qn) * ((unsigned long long) 32))
            /*@ where alloc = qn */;
          qp = tq->_mp_d;
        }
      else
        qp = (void *)0;

      /*@ Assert exists l_np tr_size tr_cap d_size d_cap dptr nn_g dn_g zd_g,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          nn_g == nn && dn_g == dn && zd_g == zd &&
          q != 0 && tq != 0 && qp != 0 &&
          qn == nn_g - dn_g + 1 &&
          nn_g >= dn_g && dn_g > 0 && nn_g <= INT_MAX &&
          Zlength(l_np) == nn_g &&
          list_within_bound(UINT_MOD, l_np) &&
          list_to_Z(UINT_MOD, l_np) == Zabs(zn) &&
          is_compact_Z(UINT_MOD, Zabs(zn), nn_g) &&
          is_compact_Z(UINT_MOD, Zabs(zd_g), dn_g) &&
          zn != 0 &&
          ns == tr_size && ds == d_size && qs == (ds ^ ns) &&
          same_sign(zn, tr_size) &&
          Zabs(tr_size) == nn_g &&
          Zabs(tr_size) <= tr_cap &&
          same_sign(zd_g, d_size) &&
          Zabs(d_size) == dn_g &&
          Zabs(d_size) <= d_cap &&
          zd_g != 0 &&
          mode == GMP_DIV_TRUNC &&
          optional_q_undef(qp, nn_g - dn_g + 1) *
          UIntArray::full(np, nn_g, l_np) *
          UIntArray::undef_seg(np, nn_g, tr_cap) *
          store(&(tr->_mp_size), tr_size) *
          store(&(tr->_mp_alloc), tr_cap) *
          store(&(tr->_mp_d), unsigned int *, np) *
          store(&(tq->_mp_size), 0) *
          store(&(tq->_mp_alloc), qn) *
          store(&(tq->_mp_d), unsigned int *, qp) *
          mpd_store_Z_compact(UINT_MOD, dptr, Zabs(zd_g), dn_g) *
          UIntArray::undef_seg(dptr, dn_g, d_cap) *
          store(&(d->_mp_size), d_size) *
          store(&(d->_mp_alloc), d_cap) *
          store(&(d->_mp_d), unsigned int *, dptr) *
          store_Z(n, zn) *
          optional_store_Z(q, old_q) *
          optional_store_Z(r, old_r) *
          has_permission(&rn)
          $ (nonalias) nonalias_q
      */
      /*@ Assert exists l_np tr_size tr_cap d_size d_cap dptr nn_g dn_g zd_g,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          nn_g == nn && dn_g == dn && zd_g == zd &&
          q == 0 && qp == 0 &&
          qn == nn_g - dn_g + 1 &&
          nn_g >= dn_g && dn_g > 0 && nn_g <= INT_MAX &&
          Zlength(l_np) == nn_g &&
          list_within_bound(UINT_MOD, l_np) &&
          list_to_Z(UINT_MOD, l_np) == Zabs(zn) &&
          is_compact_Z(UINT_MOD, Zabs(zn), nn_g) &&
          is_compact_Z(UINT_MOD, Zabs(zd_g), dn_g) &&
          zn != 0 &&
          ns == tr_size && ds == d_size && qs == (ds ^ ns) &&
          same_sign(zn, tr_size) &&
          Zabs(tr_size) == nn_g &&
          Zabs(tr_size) <= tr_cap &&
          same_sign(zd_g, d_size) &&
          Zabs(d_size) == dn_g &&
          Zabs(d_size) <= d_cap &&
          zd_g != 0 &&
          mode == GMP_DIV_TRUNC &&
          optional_q_undef(qp, nn_g - dn_g + 1) *
          UIntArray::full(np, nn_g, l_np) *
          UIntArray::undef_seg(np, nn_g, tr_cap) *
          store(&(tr->_mp_size), tr_size) *
          store(&(tr->_mp_alloc), tr_cap) *
          store(&(tr->_mp_d), unsigned int *, np) *
          mpd_store_Z_compact(UINT_MOD, dptr, Zabs(zd_g), dn_g) *
          UIntArray::undef_seg(dptr, dn_g, d_cap) *
          store(&(d->_mp_size), d_size) *
          store(&(d->_mp_alloc), d_cap) *
          store(&(d->_mp_d), unsigned int *, dptr) *
          store_Z(n, zn) *
          optional_store_Z(q, old_q) *
          optional_store_Z(r, old_r) *
          has_permission(&tq) *
          has_permission(&rn)
          $ (nonalias) nonalias_noq
      */
      /*@ Assert exists l_np tr_size tr_cap d_size d_cap dptr nn_g dn_g zd_g,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          nn_g == nn && dn_g == dn && zd_g == zd &&
          r == n && n != 0 &&
          q != 0 && tq != 0 && qp != 0 &&
          qn == nn_g - dn_g + 1 &&
          nn_g >= dn_g && dn_g > 0 && nn_g <= INT_MAX &&
          Zlength(l_np) == nn_g &&
          list_within_bound(UINT_MOD, l_np) &&
          list_to_Z(UINT_MOD, l_np) == Zabs(zn) &&
          is_compact_Z(UINT_MOD, Zabs(zn), nn_g) &&
          is_compact_Z(UINT_MOD, Zabs(zd_g), dn_g) &&
          zn != 0 &&
          ns == tr_size && ds == d_size && qs == (ds ^ ns) &&
          same_sign(zn, tr_size) &&
          Zabs(tr_size) == nn_g &&
          Zabs(tr_size) <= tr_cap &&
          same_sign(zd_g, d_size) &&
          Zabs(d_size) == dn_g &&
          Zabs(d_size) <= d_cap &&
          zd_g != 0 &&
          mode == GMP_DIV_TRUNC &&
          optional_q_undef(qp, nn_g - dn_g + 1) *
          UIntArray::full(np, nn_g, l_np) *
          UIntArray::undef_seg(np, nn_g, tr_cap) *
          store(&(tr->_mp_size), tr_size) *
          store(&(tr->_mp_alloc), tr_cap) *
          store(&(tr->_mp_d), unsigned int *, np) *
          store(&(tq->_mp_size), 0) *
          store(&(tq->_mp_alloc), qn) *
          store(&(tq->_mp_d), unsigned int *, qp) *
          mpd_store_Z_compact(UINT_MOD, dptr, Zabs(zd_g), dn_g) *
          UIntArray::undef_seg(dptr, dn_g, d_cap) *
          store(&(d->_mp_size), d_size) *
          store(&(d->_mp_alloc), d_cap) *
          store(&(d->_mp_d), unsigned int *, dptr) *
          store_Z(n, zn) *
          optional_store_Z(q, old_q) *
          has_permission(&rn)
          $ (r_eq_n) r_eq_n_q
      */
      /*@ Assert exists l_np tr_size tr_cap d_size d_cap dptr nn_g dn_g zd_g,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          nn_g == nn && dn_g == dn && zd_g == zd &&
          r == n && n != 0 &&
          zn != 0 &&
          q != 0 && tq != 0 && qp != 0 &&
          qn == nn_g - dn_g + 1 &&
          nn_g >= dn_g && dn_g > 0 && nn_g <= INT_MAX &&
          Zlength(l_np) == nn_g &&
          list_within_bound(UINT_MOD, l_np) &&
          list_to_Z(UINT_MOD, l_np) == Zabs(zn) &&
          is_compact_Z(UINT_MOD, Zabs(zn), nn_g) &&
          is_compact_Z(UINT_MOD, Zabs(zd_g), dn_g) &&
          zn != 0 &&
          ns == tr_size && ds == d_size && qs == (ds ^ ns) &&
          same_sign(zn, tr_size) &&
          Zabs(tr_size) == nn_g &&
          Zabs(tr_size) <= tr_cap &&
          same_sign(zd_g, d_size) &&
          Zabs(d_size) == dn_g &&
          Zabs(d_size) <= d_cap &&
          zd_g != 0 &&
          mode == GMP_DIV_TRUNC &&
          optional_q_undef(qp, nn_g - dn_g + 1) *
          UIntArray::full(np, nn_g, l_np) *
          UIntArray::undef_seg(np, nn_g, tr_cap) *
          store(&(tr->_mp_size), tr_size) *
          store(&(tr->_mp_alloc), tr_cap) *
          store(&(tr->_mp_d), unsigned int *, np) *
          store(&(tq->_mp_size), 0) *
          store(&(tq->_mp_alloc), qn) *
          store(&(tq->_mp_d), unsigned int *, qp) *
          mpd_store_Z_compact(UINT_MOD, dptr, Zabs(zd_g), dn_g) *
          UIntArray::undef_seg(dptr, dn_g, d_cap) *
          store(&(d->_mp_size), d_size) *
          store(&(d->_mp_alloc), d_cap) *
          store(&(d->_mp_d), unsigned int *, dptr) *
          store_Z(n, zn) *
          optional_store_Z(q, old_q) *
          has_permission(&rn)
          $ (r_eq_n_read0) r_eq_n_read0_q
      */
      /*@ Assert exists l_np tr_size tr_cap d_size d_cap dptr nn_g dn_g zd_g,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          nn_g == nn && dn_g == dn && zd_g == zd &&
          r == n && n != 0 &&
          q == 0 && qp == 0 &&
          qn == nn_g - dn_g + 1 &&
          nn_g >= dn_g && dn_g > 0 && nn_g <= INT_MAX &&
          Zlength(l_np) == nn_g &&
          list_within_bound(UINT_MOD, l_np) &&
          list_to_Z(UINT_MOD, l_np) == Zabs(zn) &&
          is_compact_Z(UINT_MOD, Zabs(zn), nn_g) &&
          is_compact_Z(UINT_MOD, Zabs(zd_g), dn_g) &&
          zn != 0 &&
          ns == tr_size && ds == d_size && qs == (ds ^ ns) &&
          same_sign(zn, tr_size) &&
          Zabs(tr_size) == nn_g &&
          Zabs(tr_size) <= tr_cap &&
          same_sign(zd_g, d_size) &&
          Zabs(d_size) == dn_g &&
          Zabs(d_size) <= d_cap &&
          zd_g != 0 &&
          mode == GMP_DIV_TRUNC &&
          optional_q_undef(qp, nn_g - dn_g + 1) *
          UIntArray::full(np, nn_g, l_np) *
          UIntArray::undef_seg(np, nn_g, tr_cap) *
          store(&(tr->_mp_size), tr_size) *
          store(&(tr->_mp_alloc), tr_cap) *
          store(&(tr->_mp_d), unsigned int *, np) *
          mpd_store_Z_compact(UINT_MOD, dptr, Zabs(zd_g), dn_g) *
          UIntArray::undef_seg(dptr, dn_g, d_cap) *
          store(&(d->_mp_size), d_size) *
          store(&(d->_mp_alloc), d_cap) *
          store(&(d->_mp_d), unsigned int *, dptr) *
          store_Z(n, zn) *
          optional_store_Z(q, old_q) *
          has_permission(&tq) *
          has_permission(&rn)
          $ (r_eq_n) r_eq_n_noq
      */
      /*@ Assert exists l_np tr_size tr_cap d_size d_cap dptr nn_g dn_g zd_g,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          nn_g == nn && dn_g == dn && zd_g == zd &&
          r == n && n != 0 &&
          zn != 0 &&
          q == 0 && qp == 0 &&
          qn == nn_g - dn_g + 1 &&
          nn_g >= dn_g && dn_g > 0 && nn_g <= INT_MAX &&
          Zlength(l_np) == nn_g &&
          list_within_bound(UINT_MOD, l_np) &&
          list_to_Z(UINT_MOD, l_np) == Zabs(zn) &&
          is_compact_Z(UINT_MOD, Zabs(zn), nn_g) &&
          is_compact_Z(UINT_MOD, Zabs(zd_g), dn_g) &&
          zn != 0 &&
          ns == tr_size && ds == d_size && qs == (ds ^ ns) &&
          same_sign(zn, tr_size) &&
          Zabs(tr_size) == nn_g &&
          Zabs(tr_size) <= tr_cap &&
          same_sign(zd_g, d_size) &&
          Zabs(d_size) == dn_g &&
          Zabs(d_size) <= d_cap &&
          zd_g != 0 &&
          mode == GMP_DIV_TRUNC &&
          optional_q_undef(qp, nn_g - dn_g + 1) *
          UIntArray::full(np, nn_g, l_np) *
          UIntArray::undef_seg(np, nn_g, tr_cap) *
          store(&(tr->_mp_size), tr_size) *
          store(&(tr->_mp_alloc), tr_cap) *
          store(&(tr->_mp_d), unsigned int *, np) *
          mpd_store_Z_compact(UINT_MOD, dptr, Zabs(zd_g), dn_g) *
          UIntArray::undef_seg(dptr, dn_g, d_cap) *
          store(&(d->_mp_size), d_size) *
          store(&(d->_mp_alloc), d_cap) *
          store(&(d->_mp_d), unsigned int *, dptr) *
          store_Z(n, zn) *
          optional_store_Z(q, old_q) *
          has_permission(&tq) *
          has_permission(&rn)
          $ (r_eq_n_read0) r_eq_n_read0_noq
      */
      /*@ Given l_np tr_size tr_cap d_size d_cap dptr nn_g dn_g zd_g */
      /*@ Branch name
          nonalias_q: q != 0 && zd != 0;
          nonalias_noq: q == 0 && zd != 0
          $ (nonalias)
      */
      /*@ Branch name
          r_eq_n_q: q != 0 && r == n && zd != 0;
          r_eq_n_noq: q == 0 && r == n && zd != 0
          $ (r_eq_n)
      */
      /*@ Branch name
          r_eq_n_read0_q: q != 0 && r == n && zd != 0;
          r_eq_n_read0_noq: q == 0 && r == n && zd != 0
          $ (r_eq_n_read0)
      */
      mpn_div_qr(qp, np, nn, d->_mp_d, dn)
        /*@ where qp0 = qp, np0 = np, dp0 = dptr,
                  nn0 = nn_g, dn0 = dn_g, l_np = l_np,
                  d_orig = Zabs(zd_g) $ (nonalias) nonalias_q nonalias_noq
            where qp0 = qp, np0 = np, dp0 = dptr,
                  nn0 = nn_g, dn0 = dn_g, l_np = l_np,
                  d_orig = Zabs(zd_g) $ (r_eq_n) r_eq_n_q r_eq_n_noq
            where qp0 = qp, np0 = np, dp0 = dptr,
                  nn0 = nn_g, dn0 = dn_g, l_np = l_np,
                  d_orig = Zabs(zd_g) $ (r_eq_n_read0) r_eq_n_read0_q r_eq_n_read0_noq */;
      /*@ Given l_q l_rem l_tail qv rv */

      /*@
        same_sign(zd_g, d_size) &&
        Zabs(d_size) == dn_g &&
        Zabs(d_size) <= d_cap &&
        mpd_store_Z_compact(UINT_MOD, dptr, Zabs(zd_g), dn_g) *
        UIntArray::undef_seg(dptr, dn_g, d_cap) *
        store(&(d->_mp_size), d_size) *
        store(&(d->_mp_alloc), d_cap) *
        store(&(d->_mp_d), unsigned int *, dptr)
        $ (nonalias r_eq_n r_eq_n_read0) nonalias_q nonalias_noq r_eq_n_q r_eq_n_noq r_eq_n_read0_q r_eq_n_read0_noq
        which implies
        store_Z(d, zd_g)
      */

      if (qp)
        {
          qn -= (qp[qn - 1] == 0);
          tq->_mp_size = qs < 0 ? -qn : qn;
        }
      /*@
          exists qtr,
            same_sign_or_zero(qtr, qs) &&
            Zabs(qtr) == qv &&
            store(&qp, unsigned int *, qp) *
            has_permission(&qn) *
            store_Z(tq, qtr)
          $ (nonalias) nonalias_q
      */
      /*@
          exists qtr,
            same_sign_or_zero(qtr, qs) &&
            Zabs(qtr) == qv &&
            store(&qp, unsigned int *, qp) *
            has_permission(&qn) *
            store_Z(tq, qtr)
          $ (r_eq_n) r_eq_n_q
      */
      /*@
          exists qtr,
            same_sign_or_zero(qtr, qs) &&
            Zabs(qtr) == qv &&
            store(&qp, unsigned int *, qp) *
            has_permission(&qn) *
            store_Z(tq, qtr)
          $ (r_eq_n_read0) r_eq_n_read0_q
      */
      /*@ Branch join nonalias_q into nonalias_q_done with emp $ (nonalias) */
      /*@ Branch join r_eq_n_q into r_eq_n_q_done with emp $ (r_eq_n) */
      /*@ Branch join r_eq_n_read0_q into r_eq_n_read0_q_done with emp $ (r_eq_n_read0) */

      rn = mpn_normalized_size(np, dn)
        /*@ where (plain) $ (nonalias r_eq_n) nonalias_q_done nonalias_noq r_eq_n_q_done r_eq_n_noq
            where (read0) $ (r_eq_n_read0) r_eq_n_read0_q_done r_eq_n_read0_noq */;
      tr->_mp_size = ns < 0 ? -rn : rn;
      /*@
          exists rtr,
            same_sign_or_zero(rtr, ns) &&
            Zabs(rtr) == Zabs(zn) % Zabs(zd) &&
            mpz_div_qr_ret_ok(rn, rtr) &&
            store(&np, unsigned int *, np) *
            store_Z(tr, rtr)
          $ (nonalias) nonalias_q_done
      */
      /*@
          exists rtr,
            same_sign_or_zero(rtr, ns) &&
            Zabs(rtr) == Zabs(zn) % Zabs(zd) &&
            mpz_div_qr_ret_ok(rn, rtr) &&
            store(&np, unsigned int *, np) *
            store_Z(tr, rtr)
          $ (nonalias) nonalias_noq
      */
      /*@
          exists rtr,
            same_sign_or_zero(rtr, ns) &&
            Zabs(rtr) == Zabs(zn) % Zabs(zd) &&
            mpz_div_qr_ret_ok(rn, rtr) &&
            store(&np, unsigned int *, np) *
            store_Z(tr, rtr)
          $ (r_eq_n) r_eq_n_q_done
      */
      /*@
          exists rtr,
            same_sign_or_zero(rtr, ns) &&
            Zabs(rtr) == Zabs(zn) % Zabs(zd) &&
            mpz_div_qr_ret_ok(rn, rtr) &&
            store(&np, unsigned int *, np) *
            store_Z_read0(tr, rtr)
          $ (r_eq_n_read0) r_eq_n_read0_q_done
      */
      /*@
          exists rtr,
            same_sign_or_zero(rtr, ns) &&
            Zabs(rtr) == Zabs(zn) % Zabs(zd) &&
            mpz_div_qr_ret_ok(rn, rtr) &&
            store(&np, unsigned int *, np) *
            store_Z(tr, rtr)
          $ (r_eq_n) r_eq_n_noq
      */
      /*@
          exists rtr,
            same_sign_or_zero(rtr, ns) &&
            Zabs(rtr) == Zabs(zn) % Zabs(zd) &&
            mpz_div_qr_ret_ok(rn, rtr) &&
            store(&np, unsigned int *, np) *
            store_Z_read0(tr, rtr)
          $ (r_eq_n_read0) r_eq_n_read0_noq
      */
      /*@ Branch join nonalias_q_done into nonalias_q_rem with emp $ (nonalias) */
      /*@ Branch join nonalias_noq into nonalias_noq_rem with emp $ (nonalias) */
      /*@ Branch join r_eq_n_q_done into r_eq_n_q_rem with emp $ (r_eq_n) */
      /*@ Branch join r_eq_n_read0_q_done into r_eq_n_read0_q_rem with emp $ (r_eq_n_read0) */
      /*@ Branch join r_eq_n_noq into r_eq_n_noq_rem with emp $ (r_eq_n) */
      /*@ Branch join r_eq_n_read0_noq into r_eq_n_read0_noq_rem with emp $ (r_eq_n_read0) */
      if (mode == GMP_DIV_FLOOR && qs < 0 && rn != 0)
        {
          /*@ Branch clear all */
          if (q)
            {
              mpz_sub_ui(tq, tq, 1) /*@ where (r_eq_a) b0 = 1 */;
            }

          if (r)
            {
            mpz_add(tr, tr, d)
              /*@ where (r_eq_a) zb = zd $ (nonalias) nonalias_q_rem nonalias_noq_rem
                  where (r_eq_a) zb = zd $ (r_eq_n) r_eq_n_q_rem r_eq_n_noq_rem
            where (r_eq_a) zb = zd $ (r_eq_n_read0) r_eq_n_read0_q_rem r_eq_n_read0_noq_rem */;
            }
        }
      else if (mode == GMP_DIV_CEIL && qs >= 0 && rn != 0)
        {
          /*@ Branch clear all */
          if (q)
            {
              mpz_add_ui(tq, tq, 1) /*@ where (r_eq_a) b0 = 1 */;
            }

          if (r)
            {
            mpz_sub(tr, tr, d)
              /*@ where (r_eq_a) zb = zd $ (nonalias) nonalias_q_rem nonalias_noq_rem
                  where (r_eq_a) zb = zd $ (r_eq_n) r_eq_n_q_rem r_eq_n_noq_rem
            where (r_eq_a) zb = zd $ (r_eq_n_read0) r_eq_n_read0_q_rem r_eq_n_read0_noq_rem */;
            }
        }

      if (q)
        {
          mpz_swap(tq, q) /*@ where (plain) */;
          mpz_clear(tq);
          free_mpz_struct(tq);
        }

      if (r)
        mpz_swap(tr, r)
          /*@ where (plain) $ (nonalias r_eq_n) nonalias_q_rem nonalias_noq_rem r_eq_n_q_rem r_eq_n_noq_rem
              where (u_read0) $ (r_eq_n_read0) r_eq_n_read0_q_rem r_eq_n_read0_noq_rem */;

      mpz_clear(tr);
      free_mpz_struct(tr);

      /*@ Branch join nonalias_q_rem nonalias_noq_rem into nonalias_done with Assert
          exists qout rout,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          mpz_div_qr_math(mode, zn, zd, qout, rout) &&
          mpz_div_qr_ret_ok(rn, rout) &&
          store_Z(n, zn) *
          store_Z(d, zd) *
          optional_store_Z(q, qout) *
          optional_store_Z(r, rout) *
          has_permission(&np) *
          has_permission(&qp) *
          has_permission(&qn) *
          has_permission(&tq) *
          has_permission(&tr) *
          has_permission(&nn) *
          has_permission(&dn) *
          has_permission(&qs) *
          has_permission(&ds) *
          has_permission(&ns)
          $ (nonalias)
      */
      /*@ Branch join r_eq_n_q_rem r_eq_n_noq_rem into r_eq_n_done with Assert
          exists qout rout,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          r == n &&
          mpz_div_qr_math(mode, zn, zd, qout, rout) &&
          mpz_div_qr_ret_ok(rn, rout) &&
          store_Z(n, rout) *
          store_Z(d, zd) *
          optional_store_Z(q, qout) *
          has_permission(&np) *
          has_permission(&qp) *
          has_permission(&qn) *
          has_permission(&tq) *
          has_permission(&tr) *
          has_permission(&nn) *
          has_permission(&dn) *
          has_permission(&qs) *
          has_permission(&ds) *
          has_permission(&ns)
          $ (r_eq_n)
      */
      /*@ Branch join r_eq_n_read0_q_rem r_eq_n_read0_noq_rem into r_eq_n_read0_done with Assert
          exists qout rout,
          q == q0 && r == r0 && n == n0 &&
          d == d0 && mode == mode0 &&
          r == n &&
          zn != 0 &&
          mpz_div_qr_math(mode, zn, zd, qout, rout) &&
          mpz_div_qr_ret_ok(rn, rout) &&
          store_Z_read0(n, rout) *
          store_Z(d, zd) *
          optional_store_Z(q, qout) *
          has_permission(&np) *
          has_permission(&qp) *
          has_permission(&qn) *
          has_permission(&tq) *
          has_permission(&tr) *
          has_permission(&nn) *
          has_permission(&dn) *
          has_permission(&qs) *
          has_permission(&ds) *
          has_permission(&ns)
          $ (r_eq_n_read0)
      */
      return rn != 0;
    }
}
