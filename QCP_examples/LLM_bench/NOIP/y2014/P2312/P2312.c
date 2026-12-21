#include "equation_bigint.h"

/*@ Extern
 (IntArray::full : Z -> Z -> list Z -> Assertion)
 (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (PtrArray::full : Z -> Z -> list Z -> Assertion)
 (PtrArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (Znth : {A} -> Z -> list A -> A -> A)
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (replace_Znth : {A} -> Z -> A -> list A -> list A)
 (decimal_value : list Z -> Z)
 (EquationObjectValue : Z -> list Z -> Z)
 (EquationObjectRep : list Z -> Z -> Z -> Z -> Prop)
 (EquationObject : Z -> Z -> Assertion)
 (EquationCoefficientObjects : list Z -> list Z -> Z -> Z -> Assertion)
 (EquationFastPre : list Z -> Z -> Z -> Prop)
 (EquationPolynomial : list Z -> Z -> Z)
 (EquationSuffix : list Z -> Z -> Z -> Z -> Z)
 (EquationSpec : list Z -> Z -> Z -> list Z -> Prop)
 (prime : Z -> Prop)
 (EquationResidues : list Z -> Z -> Z -> list Z -> Prop)
 (EquationClasses : list Z -> Z -> Z -> list Z -> Prop)
 (EquationBlockRoots : list Z -> Z -> Z -> list Z -> Z -> list Z -> Prop)
 (Z::min : Z -> Z -> Z)
 (Z::max : Z -> Z -> Z)
 (Z::pow : Z -> Z -> Z)
 (Z::abs : Z -> Z)
 (Z::modulo : Z -> Z -> Z)
*/
/*@ include strategies "int_array.strategies" */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2312.equation_fast_lib */


int equation_mod(struct EquationBigInt *number, int modulus)
/*@ With (ds : list Z) (len : Z) (sgn : Z) (v : Z)
 Require 10007 <= modulus && modulus <= 2000000 && 1 <= len && len <= 10001 && EquationObjectRep(ds,len,sgn,v) && data_at(field_addr(number, EquationBigInt, sign), int, sgn) *
 data_at(field_addr(number, EquationBigInt, length), int, len) *
 IntArray::full(field_addr(number, EquationBigInt, digits),10610,ds)
 Ensure 0 <= __return && __return < modulus &&
 __return == decimal_value(sublist(0,len,ds)) % modulus && data_at(field_addr(number, EquationBigInt, sign), int, sgn) *
 data_at(field_addr(number, EquationBigInt, length), int, len) *
 IntArray::full(field_addr(number, EquationBigInt, digits),10610,ds)
*/
{
    int value = 0;
    int i = number->length - 1;
    /*@ Inv Assert number == number@pre && modulus == modulus@pre &&
 1 <= len && len <= 10001 && EquationObjectRep(ds,len,sgn,v) && 10007 <= modulus && modulus <= 2000000 &&
 -1 <= i && i < len && 0 <= value && value < modulus &&
 value == decimal_value(sublist(i+1,len,ds)) % modulus && data_at(field_addr(number, EquationBigInt, sign), int, sgn) *
 data_at(field_addr(number, EquationBigInt, length), int, len) *
 IntArray::full(field_addr(number, EquationBigInt, digits),10610,ds) by array_length
 */
    while (i >= 2) {
        int chunk = number->digits[i] * 100
                  + number->digits[i-1] * 10 + number->digits[i-2];
        value = (value * 1000 + chunk) % modulus;
        i = i - 3;
    }
    /*@ Inv Assert number == number@pre && modulus == modulus@pre &&
 1 <= len && len <= 10001 && EquationObjectRep(ds,len,sgn,v) && 10007 <= modulus && modulus <= 2000000 &&
 -1 <= i && i <= 1 && i < len && 0 <= value && value < modulus &&
 value == decimal_value(sublist(i+1,len,ds)) % modulus && data_at(field_addr(number, EquationBigInt, sign), int, sgn) *
 data_at(field_addr(number, EquationBigInt, length), int, len) *
 IntArray::full(field_addr(number, EquationBigInt, digits),10610,ds) by array_length
 */
    while (i >= 0) {
        value = (value * 10 + number->digits[i]) % modulus;
        i = i - 1;
    }
    return value;
}

int equation_prime(int p)
/*@ Require 10007 <= p && p <= 2000000 && p % 2 == 1
 Ensure 0 <= __return && __return <= 1 && (__return == 1 <=> prime(p))
*/
{
    int d = 3;
    /*@ Inv Assert p == p@pre && 10007 <= p && p <= 2000000 && p % 2 == 1 &&
 3 <= d && d <= 1417 && d % 2 == 1 &&
 (forall k, 3 <= k && k < d && k % 2 == 1 => p % k != 0)
 */
    while (d * d <= p) {
        if (p % d == 0)
            return 0;
        d = d + 2;
    }
    return 1;
}

int equation_modulus(struct EquationBigInt *number, int first)
/*@ With (ds : list Z) (len : Z) (sgn : Z)
 Require 10007 <= first && first <= 1000003 && first % 2 == 1 && 1 <= len && len <= 10001 && EquationObjectRep(ds,len,sgn,EquationObjectValue(sgn,sublist(0,len,ds))) &&
 0 < Z::abs(EquationObjectValue(sgn,sublist(0,len,ds))) && Z::abs(EquationObjectValue(sgn,sublist(0,len,ds))) <= Z::pow(10,10000) && data_at(field_addr(number, EquationBigInt, sign), int, sgn) *
 data_at(field_addr(number, EquationBigInt, length), int, len) *
 IntArray::full(field_addr(number, EquationBigInt, digits),10610,ds)
 Ensure first <= __return && __return <= 1999999 &&
 __return % 2 == 1 && prime(__return) && EquationObjectValue(sgn,sublist(0,len,ds)) % __return != 0 && data_at(field_addr(number, EquationBigInt, sign), int, sgn) *
 data_at(field_addr(number, EquationBigInt, length), int, len) *
 IntArray::full(field_addr(number, EquationBigInt, digits),10610,ds)
*/
{
    int p = first;
    /*@ Inv Assert number == number@pre && first == first@pre &&
 10007 <= first && first <= 1000003 && first % 2 == 1 && 1 <= len && len <= 10001 && EquationObjectRep(ds,len,sgn,EquationObjectValue(sgn,sublist(0,len,ds))) &&
 0 < Z::abs(EquationObjectValue(sgn,sublist(0,len,ds))) && Z::abs(EquationObjectValue(sgn,sublist(0,len,ds))) <= Z::pow(10,10000) &&
 first <= p && p <= 1999999 && p % 2 == 1 &&
 (exists q, first <= q && q <= 1999999 && prime(q) && q % 2 == 1 &&
  EquationObjectValue(sgn,sublist(0,len,ds)) % q != 0 && p <= q) && data_at(field_addr(number, EquationBigInt, sign), int, sgn) *
 data_at(field_addr(number, EquationBigInt, length), int, len) *
 IntArray::full(field_addr(number, EquationBigInt, digits),10610,ds) by array_length
 */
    while (1) {
        int is_prime = equation_prime(p);
        if (is_prime != 0) {
            int residue = equation_mod(number,p);
            if (residue != 0)
                return p;
        }
        p = p + 2;
    }
}

int equation_compare(struct EquationBigInt *acc, struct EquationBigInt *number)
/*@  With (aa : list Z) (bb : list Z) (a_len : Z) (b_len : Z)
 (asign : Z) (bsign : Z) (av : Z) (bv : Z)
 Require 1 <= a_len && a_len <= 10608 && 1 <= b_len && b_len <= 10001 &&
  EquationObjectRep(aa,a_len,asign,av) && EquationObjectRep(bb,b_len,bsign,bv) && data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, a_len) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, aa) *
data_at(field_addr(number, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(number, EquationBigInt, length), int, b_len) *
 IntArray::full(field_addr(number, EquationBigInt, digits), 10610, bb)
 Ensure -1 <= __return && __return <= 1 &&
  (__return == 0 <=> Z::abs(av) == Z::abs(bv)) &&
  (__return == 1 <=> Z::abs(av) > Z::abs(bv)) &&
  (__return == -1 <=> Z::abs(av) < Z::abs(bv)) && data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, a_len) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, aa) *
data_at(field_addr(number, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(number, EquationBigInt, length), int, b_len) *
 IntArray::full(field_addr(number, EquationBigInt, digits), 10610, bb)
*/
{
    int alen = acc->length;
    int blen = number->length;
    if (alen > blen)
        return 1;
    if (alen < blen)
        return -1;
    int i = alen - 1;

    /*@ Inv Assert acc == acc@pre && number == number@pre &&
 alen == a_len && blen == b_len && alen == blen &&
 1 <= alen && alen <= 10608 && 1 <= blen && blen <= 10001 &&
 -1 <= i && i < alen &&
 EquationObjectRep(aa,alen,asign,av) && EquationObjectRep(bb,blen,bsign,bv) &&
 (forall j, i < j && j < alen => aa[j] == bb[j]) && data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, aa) *
data_at(field_addr(number, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(number, EquationBigInt, length), int, blen) *
 IntArray::full(field_addr(number, EquationBigInt, digits), 10610, bb) by array_length
*/

    while (i >= 0) {
        int a = acc->digits[i];
        int b = number->digits[i];
        if (a > b)
            return 1;
        if (a < b)
            return -1;
        i = i - 1;
    }
    return 0;
}

int equation_exact(struct EquationBigInt **coefficients, int n, int x,
                   struct EquationBigInt *acc)
/*@  With (ps : list Z) (cs : list Z) (a0 : list Z) (l0 : Z) (s0 : Z)
 Require 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
  Zlength(ps) == n+1 && EquationFastPre(cs,n,x) &&
  (forall j, 0 <= j && j <= n => -Z::pow(10,10000) <= cs[j] && cs[j] <= Z::pow(10,10000)) &&
  PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,n+1) * data_at(field_addr(acc, EquationBigInt, sign), int, s0) *
 data_at(field_addr(acc, EquationBigInt, length), int, l0) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a0)
 Ensure exists a alen asign,
  0 <= __return && __return <= 1 &&
  (__return == 1 <=> EquationPolynomial(cs,x) == 0) &&
  EquationObjectRep(a,alen,asign,EquationPolynomial(cs,x)) &&
  PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,n+1) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a)
*/
{
    acc->digits[0] = 0;
    acc->length = 1;
    acc->sign = 0;
    int degree = n;

    /*@ Inv Assert exists a alen asign, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 &&
 -1 <= degree && degree <= n && 1 <= alen && alen <= 10001+6*(n-degree) &&
 EquationObjectRep(a,alen,asign,EquationSuffix(cs,degree,n,x)) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,n+1) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

    while (degree >= 0) {
        int carry = 0;
        int i = 0;

        /*@ Inv Assert exists a old alen asign, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 &&
 0 <= degree && degree <= n && 1 <= alen && alen <= 10001+6*(n-degree) &&
 Zlength(old) == 10610 && 0 <= i && i <= alen && 0 <= carry && carry < x &&
 EquationObjectRep(old,alen,asign,EquationSuffix(cs,degree,n,x)) &&
 decimal_value(sublist(0,i,a))+carry*Z::pow(10,i) == decimal_value(sublist(0,i,old))*x &&
 (forall j, i <= j && j < alen => a[j] == old[j]) &&
 (forall j, 0 <= j && j < alen => 0 <= a[j] && a[j] <= 9) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,n+1) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

        while (i < acc->length) {
            int value = acc->digits[i] * x + carry;
            acc->digits[i] = value % 10;
            carry = value / 10;
            i = i + 1;
        }

        /*@ Inv Assert exists a alen asign, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 &&
 0 <= degree && degree <= n && -1 <= asign && asign <= 1 &&
 1 <= i && i <= 10001+6*(n-degree) && i <= alen && alen <= i+6 && alen <= 10607 &&
 0 <= carry && carry < x && carry*Z::pow(10,alen-i) < 1000000 &&
 (forall j, 0 <= j && j < alen => 0 <= a[j] && a[j] <= 9) &&
 asign*(decimal_value(sublist(0,alen,a))+carry*Z::pow(10,alen)) == EquationSuffix(cs,degree,n,x)*x &&
 (carry == 0 => EquationObjectRep(a,alen,asign,EquationSuffix(cs,degree,n,x)*x)) &&
 (asign == 0 => alen == 1 && carry == 0 && a[0] == 0) &&
 (asign != 0 => decimal_value(sublist(0,alen,a))+carry*Z::pow(10,alen) > 0) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,n+1) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

        while (carry > 0) {
            acc->digits[acc->length] = carry % 10;
            carry = carry / 10;
            acc->length = acc->length + 1;
        }
        /*@ Assert exists a alen asign bds blen bsign, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 &&
 0 <= degree && degree <= n && 1 <= alen && alen <= 10607 &&
 1 <= blen && blen <= 10001 && EquationObjectRep(bds,blen,bsign,cs[degree]) &&
 EquationObjectRep(a,alen,asign,EquationSuffix(cs,degree,n,x)*x) && carry == 0 &&
 1 <= i && i <= 10001+6*(n-degree) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,degree) *
 EquationCoefficientObjects(ps,cs,degree+1,n+1) * data_at(field_addr(ps[degree], EquationBigInt, sign), int, bsign) *
 data_at(field_addr(ps[degree], EquationBigInt, length), int, blen) *
 IntArray::full(field_addr(ps[degree], EquationBigInt, digits), 10610, bds) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a)
*/
        struct EquationBigInt *coefficient = coefficients[degree];
        int blen = coefficient->length;
        int bsign = coefficient->sign;
        if (acc->sign == 0) {
            i = 0;

            /*@ Inv Assert exists a alen asign bds, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 && 0 <= degree && degree <= n && coefficient == ps[degree] &&
 1 <= blen && blen <= 10001 && -1 <= bsign && bsign <= 1 &&
 EquationObjectRep(bds,blen,bsign,cs[degree]) &&
 1 <= alen && alen <= 10608 && asign == 0 &&
 0 <= i && i <= blen && carry == 0 && EquationSuffix(cs,degree,n,x) == 0 &&
 (forall j, 0 <= j && j < i => a[j] == bds[j]) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,degree) *
 EquationCoefficientObjects(ps,cs,degree+1,n+1) * data_at(field_addr(coefficient, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(coefficient, EquationBigInt, length), int, blen) *
 IntArray::full(field_addr(coefficient, EquationBigInt, digits), 10610, bds) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

            while (i < blen) {
                acc->digits[i] = coefficient->digits[i];
                i = i + 1;
            }
            acc->length = blen;
            acc->sign = bsign;
        } else {
            if (bsign != 0) {
                if (acc->sign == bsign) {
                    int limit = acc->length;
                    if (blen > limit)
                        limit = blen;
                    carry = 0;
                    i = 0;

                    /*@ Inv Assert exists a old alen asign bds, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 && 0 <= degree && degree <= n && coefficient == ps[degree] &&
 1 <= blen && blen <= 10001 && -1 <= bsign && bsign <= 1 &&
 EquationObjectRep(bds,blen,bsign,cs[degree]) &&
 1 <= alen && alen <= 10608 &&
 asign == bsign && asign != 0 && limit == Z::max(alen,blen) && limit <= 10607 &&
 0 <= i && i <= limit && 0 <= carry && carry <= 1 && Zlength(old) == 10610 &&
 EquationObjectRep(old,alen,asign,EquationSuffix(cs,degree,n,x)*x) &&
 decimal_value(sublist(0,i,a))+carry*Z::pow(10,i) ==
  decimal_value(sublist(0,Z::min(i,alen),old))+decimal_value(sublist(0,Z::min(i,blen),bds)) &&
 (forall j, i <= j && j < alen => a[j] == old[j]) &&
 (forall j, 0 <= j && j < i => 0 <= a[j] && a[j] <= 9) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,degree) *
 EquationCoefficientObjects(ps,cs,degree+1,n+1) * data_at(field_addr(coefficient, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(coefficient, EquationBigInt, length), int, blen) *
 IntArray::full(field_addr(coefficient, EquationBigInt, digits), 10610, bds) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

                    while (i < limit) {
                        int a = 0;
                        int b = 0;
                        if (i < acc->length)
                            a = acc->digits[i];
                        if (i < blen)
                            b = coefficient->digits[i];
                        int value = a + b + carry;
                        acc->digits[i] = value % 10;
                        carry = value / 10;
                        i = i + 1;
                    }
                    acc->length = limit;
                    if (carry != 0) {
                        acc->digits[acc->length] = carry;
                        acc->length = acc->length + 1;
                    }
                } else {
                    int comparison = equation_compare(acc, coefficient);
                    int borrow = 0;
                    i = 0;
                    if (comparison >= 0) {

                        /*@ Inv Assert exists a old alen asign bds, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 && 0 <= degree && degree <= n && coefficient == ps[degree] &&
 1 <= blen && blen <= 10001 && -1 <= bsign && bsign <= 1 &&
 EquationObjectRep(bds,blen,bsign,cs[degree]) &&
 1 <= alen && alen <= 10608 &&
 asign != 0 && bsign == -asign && comparison >= 0 && -1 <= comparison && comparison <= 1 &&
 0 <= i && i <= alen && 0 <= borrow && borrow <= 1 && carry == 0 && Zlength(old) == 10610 &&
 EquationObjectRep(old,alen,asign,EquationSuffix(cs,degree,n,x)*x) &&
 decimal_value(sublist(0,alen,old)) >= decimal_value(sublist(0,blen,bds)) &&
 decimal_value(sublist(0,i,a))-borrow*Z::pow(10,i) == decimal_value(sublist(0,i,old))-decimal_value(sublist(0,Z::min(i,blen),bds)) &&
 (forall j, i <= j && j < alen => a[j] == old[j]) &&
 (forall j, 0 <= j && j < i => 0 <= a[j] && a[j] <= 9) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,degree) *
 EquationCoefficientObjects(ps,cs,degree+1,n+1) * data_at(field_addr(coefficient, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(coefficient, EquationBigInt, length), int, blen) *
 IntArray::full(field_addr(coefficient, EquationBigInt, digits), 10610, bds) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

                        while (i < acc->length) {
                            int b = 0;
                            if (i < blen)
                                b = coefficient->digits[i];
                            int value = acc->digits[i] - b - borrow;
                            borrow = 0;
                            if (value < 0) {
                                value = value + 10;
                                borrow = 1;
                            }
                            acc->digits[i] = value;
                            i = i + 1;
                        }
                    } else {

                        /*@ Inv Assert exists a old alen asign bds, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 && 0 <= degree && degree <= n && coefficient == ps[degree] &&
 1 <= blen && blen <= 10001 && -1 <= bsign && bsign <= 1 &&
 EquationObjectRep(bds,blen,bsign,cs[degree]) &&
 1 <= alen && alen <= 10608 &&
 asign != 0 && bsign == -asign && comparison < 0 && -1 <= comparison && comparison <= 1 &&
 0 <= i && i <= blen && 0 <= borrow && borrow <= 1 && carry == 0 && Zlength(old) == 10610 &&
 EquationObjectRep(old,alen,asign,EquationSuffix(cs,degree,n,x)*x) &&
 decimal_value(sublist(0,alen,old)) < decimal_value(sublist(0,blen,bds)) &&
 decimal_value(sublist(0,i,a))-borrow*Z::pow(10,i) == decimal_value(sublist(0,i,bds))-decimal_value(sublist(0,Z::min(i,alen),old)) &&
 (forall j, i <= j && j < alen => a[j] == old[j]) &&
 (forall j, 0 <= j && j < i => 0 <= a[j] && a[j] <= 9) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,degree) *
 EquationCoefficientObjects(ps,cs,degree+1,n+1) * data_at(field_addr(coefficient, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(coefficient, EquationBigInt, length), int, blen) *
 IntArray::full(field_addr(coefficient, EquationBigInt, digits), 10610, bds) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

                        while (i < blen) {
                            int a = 0;
                            if (i < acc->length)
                                a = acc->digits[i];
                            int value = coefficient->digits[i] - a - borrow;
                            borrow = 0;
                            if (value < 0) {
                                value = value + 10;
                                borrow = 1;
                            }
                            acc->digits[i] = value;
                            i = i + 1;
                        }
                        acc->length = blen;
                        acc->sign = bsign;
                    }

                    /*@ Inv Assert exists a alen asign bds, coefficients == coefficients@pre && acc == acc@pre && n == n@pre && x == x@pre &&
 1 <= n && n <= 100 && 1 <= x && x <= 1000000 &&
 EquationFastPre(cs,n,x) && Zlength(ps) == n+1 && 0 <= degree && degree <= n && coefficient == ps[degree] &&
 1 <= blen && blen <= 10001 && -1 <= bsign && bsign <= 1 &&
 EquationObjectRep(bds,blen,bsign,cs[degree]) &&
 1 <= alen && alen <= 10608 && -1 <= asign && asign <= 1 &&
 asign != 0 && bsign != 0 && -1 <= comparison && comparison <= 1 &&
 0 <= i && i <= 10608 && carry == 0 && borrow == 0 &&
 (forall j, 0 <= j && j < alen => 0 <= a[j] && a[j] <= 9) &&
 asign*decimal_value(sublist(0,alen,a)) == EquationSuffix(cs,degree-1,n,x) &&
 PtrArray::full(coefficients,n+1,ps) * EquationCoefficientObjects(ps,cs,0,degree) *
 EquationCoefficientObjects(ps,cs,degree+1,n+1) * data_at(field_addr(coefficient, EquationBigInt, sign), int, bsign) *
 data_at(field_addr(coefficient, EquationBigInt, length), int, blen) *
 IntArray::full(field_addr(coefficient, EquationBigInt, digits), 10610, bds) * data_at(field_addr(acc, EquationBigInt, sign), int, asign) *
 data_at(field_addr(acc, EquationBigInt, length), int, alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits), 10610, a) by array_length
*/

                    while (acc->length > 1 && acc->digits[acc->length - 1] == 0)
                        acc->length = acc->length - 1;
                    if (acc->length == 1 && acc->digits[0] == 0)
                        acc->sign = 0;
                }
            }
        }
        degree = degree - 1;
    }
    if (acc->sign == 0)
        return 1;
    return 0;
}

int equation(struct EquationBigInt **coefficients, int n, int m,
             int *residues, struct EquationBigInt *acc, int *roots,
             int *small_coefficients, int *classes)
/*@  With (ps : list Z) (cs : list Z) (r0 : list Z) (sc0 : list Z) (cl0 : list Z)
 (roots0 : list Z) (a0 : list Z) (l0 : Z) (s0 : Z)
 Require 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 (forall k, 0 <= k && k <= n => -Z::pow(10,10000) <= cs[k] && cs[k] <= Z::pow(10,10000)) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,r0) *
 IntArray::full(small_coefficients,101,sc0) *
 IntArray::full(classes,101,cl0) *
 data_at(field_addr(acc, EquationBigInt, sign),int,s0) *
 data_at(field_addr(acc, EquationBigInt, length),int,l0) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a0) *
 IntArray::full(roots,m,roots0)
 Ensure exists rs ss cl a alen asign out,
 0 <= __return && __return <= m &&
 EquationSpec(cs,m,__return,sublist(0,__return,out)) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl) *
 data_at(field_addr(acc, EquationBigInt, sign),int,asign) *
 data_at(field_addr(acc, EquationBigInt, length),int,alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a) *
 IntArray::full(roots,m,out)

*/
{
/*@ Assert exists bds blen bsign, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 1 <= blen && blen <= 10001 && EquationObjectRep(bds,blen,bsign,cs[n]) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n) *
 EquationCoefficientObjects(ps,cs,n+1,n+1) *
 data_at(field_addr(ps[n],EquationBigInt,sign),int,bsign) *
 data_at(field_addr(ps[n],EquationBigInt,length),int,blen) *
 IntArray::full(field_addr(ps[n],EquationBigInt,digits),10610,bds) *
 IntArray::full(residues,101,r0) *
 IntArray::full(small_coefficients,101,sc0) *
 IntArray::full(classes,101,cl0) *
 data_at(field_addr(acc, EquationBigInt, sign),int,s0) *
 data_at(field_addr(acc, EquationBigInt, length),int,l0) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a0) *
 IntArray::full(roots,m,roots0)
*/
    int small = equation_modulus(coefficients[n],10007);
    int p = equation_modulus(coefficients[n],1000003);
    int class_count = 0;
    int i = 0;
/*@ Inv Assert exists rs ss, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 10007 <= small && small <= 1999999 && prime(small) &&
 cs[n] % small != 0 && 1000003 <= p && p <= 1999999 && prime(p) && cs[n] % p != 0 &&
 0 <= i && i <= n+1 && class_count == 0 &&
 EquationResidues(cs,small,i,ss) && EquationResidues(cs,p,i,rs) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl0) *
 data_at(field_addr(acc, EquationBigInt, sign),int,s0) *
 data_at(field_addr(acc, EquationBigInt, length),int,l0) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a0) *
 IntArray::full(roots,m,roots0) by array_length
*/
    while (i <= n) {
/*@ Assert exists rs ss bds blen bsign, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 10007 <= small && small <= 1999999 && prime(small) &&
 cs[n] % small != 0 && 1000003 <= p && p <= 1999999 && prime(p) && cs[n] % p != 0 &&
 0 <= i && i <= n && class_count == 0 &&
 EquationResidues(cs,small,i,ss) && EquationResidues(cs,p,i,rs) &&
 1 <= blen && blen <= 10001 && EquationObjectRep(bds,blen,bsign,cs[i]) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,i) *
 EquationCoefficientObjects(ps,cs,i+1,n+1) *
 data_at(field_addr(ps[i],EquationBigInt,sign),int,bsign) *
 data_at(field_addr(ps[i],EquationBigInt,length),int,blen) *
 IntArray::full(field_addr(ps[i],EquationBigInt,digits),10610,bds) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl0) *
 data_at(field_addr(acc, EquationBigInt, sign),int,s0) *
 data_at(field_addr(acc, EquationBigInt, length),int,l0) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a0) *
 IntArray::full(roots,m,roots0)
*/
        struct EquationBigInt *coefficient = coefficients[i];
        int r = equation_mod(coefficient,small);
        if (coefficient->sign < 0 && r != 0)
            r = small - r;
        small_coefficients[i] = r;
        r = equation_mod(coefficient,p);
        if (coefficient->sign < 0 && r != 0)
            r = p - r;
        residues[i] = r;
        i = i + 1;
    }
    int limit = small - 1;
    if (limit > m)
        limit = m;
    int r = 0;
/*@ Inv Assert exists rs ss cl, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 10007 <= small && small <= 1999999 && prime(small) &&
 cs[n] % small != 0 && 1000003 <= p && p <= 1999999 && prime(p) && cs[n] % p != 0 &&
 EquationResidues(cs,small,n+1,ss) && EquationResidues(cs,p,n+1,rs) &&
 i == n+1 && limit == Z::min(m,small-1) &&
 0 <= r && r <= limit+1 && 0 <= class_count && class_count <= n && class_count <= r &&
 EquationClasses(cs,small,r,sublist(0,class_count,cl)) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl) *
 data_at(field_addr(acc, EquationBigInt, sign),int,s0) *
 data_at(field_addr(acc, EquationBigInt, length),int,l0) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a0) *
 IntArray::full(roots,m,roots0) by array_length
*/
    while (r <= limit) {
        int value = small_coefficients[n];
        int degree = n - 1;
/*@ Inv Assert exists rs ss cl, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 10007 <= small && small <= 1999999 && prime(small) &&
 cs[n] % small != 0 && 1000003 <= p && p <= 1999999 && prime(p) && cs[n] % p != 0 &&
 EquationResidues(cs,small,n+1,ss) && EquationResidues(cs,p,n+1,rs) &&
 i == n+1 && limit == Z::min(m,small-1) &&
 0 <= r && r <= limit+1 && 0 <= class_count && class_count <= n && class_count <= r &&
 EquationClasses(cs,small,r,sublist(0,class_count,cl)) &&
 r <= limit && -1 <= degree && degree < n &&
 0 <= value && value < small &&
 value == Z::modulo(EquationSuffix(cs,degree,n,r),small) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl) *
 data_at(field_addr(acc, EquationBigInt, sign),int,s0) *
 data_at(field_addr(acc, EquationBigInt, length),int,l0) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a0) *
 IntArray::full(roots,m,roots0) by array_length
*/
        while (degree >= 0) {
            value = (int)(((long long)value * r + small_coefficients[degree]) % small);
            degree = degree - 1;
        }
        if (value == 0) {
            classes[class_count] = r;
            class_count = class_count + 1;
        }
        r = r + 1;
    }
    int count = 0;
    int base = 0;
/*@ Inv Assert exists rs ss cl a alen asign out, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 10007 <= small && small <= 1999999 && prime(small) &&
 cs[n] % small != 0 && 1000003 <= p && p <= 1999999 && prime(p) && cs[n] % p != 0 &&
 EquationResidues(cs,small,n+1,ss) && EquationResidues(cs,p,n+1,rs) &&
 0 <= class_count && class_count <= n &&
 limit == Z::min(m,small-1) &&
 EquationClasses(cs,small,limit+1,sublist(0,class_count,cl)) &&
 i == n+1 && r == limit+1 &&
 0 <= base && base <= m+small && base % small == 0 &&
 0 <= count && count <= m &&
 EquationBlockRoots(cs,m,base,sublist(0,class_count,cl),0,sublist(0,count,out)) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl) *
 data_at(field_addr(acc, EquationBigInt, sign),int,asign) *
 data_at(field_addr(acc, EquationBigInt, length),int,alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a) *
 IntArray::full(roots,m,out) by array_length
*/
    while (base <= m && class_count != 0) {
        int j = 0;
/*@ Inv Assert exists rs ss cl a alen asign out, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 10007 <= small && small <= 1999999 && prime(small) &&
 cs[n] % small != 0 && 1000003 <= p && p <= 1999999 && prime(p) && cs[n] % p != 0 &&
 EquationResidues(cs,small,n+1,ss) && EquationResidues(cs,p,n+1,rs) &&
 0 <= class_count && class_count <= n &&
 limit == Z::min(m,small-1) &&
 EquationClasses(cs,small,limit+1,sublist(0,class_count,cl)) &&
 i == n+1 && r == limit+1 &&
 0 <= base && base <= m+small && base % small == 0 &&
 0 <= count && count <= m &&
 base <= m && class_count != 0 && 0 <= j && j <= class_count &&
 EquationBlockRoots(cs,m,base,sublist(0,class_count,cl),j,sublist(0,count,out)) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl) *
 data_at(field_addr(acc, EquationBigInt, sign),int,asign) *
 data_at(field_addr(acc, EquationBigInt, length),int,alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a) *
 IntArray::full(roots,m,out) by array_length
*/
        while (j < class_count) {
            int x = base + classes[j];
            if (x > m) {
                j = class_count;
            } else {
                if (x != 0) {
                    int value = residues[n];
                    int degree = n - 1;
/*@ Inv Assert exists rs ss cl a alen asign out, coefficients == coefficients@pre && residues == residues@pre &&
 small_coefficients == small_coefficients@pre && classes == classes@pre &&
 roots == roots@pre && acc == acc@pre && n == n@pre && m == m@pre &&
 1 <= n && n <= 100 && 1 <= m && m <= 1000000 &&
 Zlength(ps) == n+1 && EquationFastPre(cs,n,m) &&
 10007 <= small && small <= 1999999 && prime(small) &&
 cs[n] % small != 0 && 1000003 <= p && p <= 1999999 && prime(p) && cs[n] % p != 0 &&
 EquationResidues(cs,small,n+1,ss) && EquationResidues(cs,p,n+1,rs) &&
 0 <= class_count && class_count <= n &&
 limit == Z::min(m,small-1) &&
 EquationClasses(cs,small,limit+1,sublist(0,class_count,cl)) &&
 i == n+1 && r == limit+1 &&
 0 <= base && base <= m+small && base % small == 0 &&
 0 <= count && count <= m &&
 base <= m && class_count != 0 && 0 <= j && j <= class_count &&
 EquationBlockRoots(cs,m,base,sublist(0,class_count,cl),j,sublist(0,count,out)) &&
 j < class_count && x == base+cl[j] && 1 <= x && x <= m &&
 count < x && -1 <= degree && degree < n &&
 0 <= value && value < p &&
 value == Z::modulo(EquationSuffix(cs,degree,n,x),p) &&
 PtrArray::full(coefficients,n+1,ps) *
 EquationCoefficientObjects(ps,cs,0,n+1) *
 IntArray::full(residues,101,rs) *
 IntArray::full(small_coefficients,101,ss) *
 IntArray::full(classes,101,cl) *
 data_at(field_addr(acc, EquationBigInt, sign),int,asign) *
 data_at(field_addr(acc, EquationBigInt, length),int,alen) *
 IntArray::full(field_addr(acc, EquationBigInt, digits),10610,a) *
 IntArray::full(roots,m,out) by array_length
*/
                    while (degree >= 0) {
                        value = (int)(((long long)value * x + residues[degree]) % p);
                        degree = degree - 1;
                    }
                    if (value == 0) {
                        int exact = equation_exact(coefficients,n,x,acc);
                        if (exact != 0) {
                            roots[count] = x;
                            count = count + 1;
                        }
                    }
                }
                j = j + 1;
            }
        }
        base = base + small;
    }
    return count /*@ by array_length */;
}
