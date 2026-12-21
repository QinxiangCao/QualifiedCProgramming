/*@ Extern
  (nil : {A} -> list A) (cons : {A} -> A -> list A -> list A)
  (app : {A} -> list A -> list A -> list A)
  (Zlength : {A} -> list A -> Z) (Znth : {A} -> Z -> list A -> A -> A)
  (replace_Znth : {A} -> Z -> A -> list A -> list A)
  (sublist : {A} -> Z -> Z -> list A -> list A)
  (should_be_equal : {A} -> A -> A -> Prop)
  (mod_normalize : Z -> Z)
  (power_mod : Z -> Z -> Z)
  (WalkSpec : list Z -> list Z -> list Z -> Z -> Z -> Prop)
  (WalkExtrema : list Z -> list Z -> Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
  (walk_survival_count : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z)
  (walk_residue_sum : list Z -> list Z -> list Z -> Z -> Z -> Z)
  (affine_product : list Z -> list Z -> Z -> Z -> Z)
  (affine_sum : list Z -> list Z -> Z -> Z -> Z)
  (small_factorial : Z -> Z)
  (FactorialInverses : list Z -> Z -> Prop)
  (interpolation_product : Z -> Z -> Z -> Z)
  (interpolation_sum : list Z -> list Z -> Z -> Z -> Z -> Z)
  (WalkFlags : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
  (WalkFactors : list Z -> list Z -> list Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
  (WalkHorizon : list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
*/
/*@ Extern
  (IntArray::full : Z -> Z -> list Z -> Assertion)
  (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
  (IntArray::undef_full : Z -> Z -> Assertion)
  (IntArray::undef_seg : Z -> Z -> Z -> Assertion)
  (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
  (IntArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
  (Int64Array::full : Z -> Z -> list Z -> Assertion)
  (Int64Array::seg : Z -> Z -> Z -> list Z -> Assertion)
  (Int64Array::undef_full : Z -> Z -> Assertion)
  (Int64Array::undef_seg : Z -> Z -> Z -> Assertion)
  (Int64Array::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
  (Int64Array::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7116.walk_compact_lib */
/*@ include strategies "../../../../verification/builtin/common.strategies" */
/*@ include strategies "../../../../verification/builtin/int_array.strategies" */
#define MOD 1000000007LL
#define MAX_N 500000
#define MAX_K 10
static long long factorial_inverse[MAX_K + 3];

long long mod_power(long long base, long long exponent)
/*@ With (b0: Z) (e0: Z)
    Require base == b0 && exponent == e0 && 0 <= base && base < MOD && 0 <= exponent && exponent <= MOD - 2
    Ensure 0 <= __return && __return < MOD && __return == power_mod(b0,e0)
*/
{
    long long answer = 1;
    /*@ Inv Assert
    0 <= exponent && exponent <= e0 && 0 <= base && base < MOD &&
    0 <= answer && answer < MOD &&
    (answer * power_mod(base,exponent)) % MOD == power_mod(b0,e0)
*/
    while (exponent) {
        if (exponent % 2 != 0) answer = answer * base % MOD;
        base = base * base % MOD;
        exponent = exponent / 2;
    }
    return answer;
}

long long sum_products(int k, const long long constant[],
                       const long long decrease[], long long last)
/*@ With (cs: list Z) (bs: list Z) (fi: list Z)
    Require 1 <= k && k <= 10 && 0 <= last && last <= 1000000000 &&
      Zlength(cs) == 10 && Zlength(bs) == 10 && Zlength(fi) == k+2 &&
      (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,cs,0) && Znth(a,cs,0) <= 1000000000 && 0 <= Znth(a,bs,0) && Znth(a,bs,0) <= 500000) &&
      FactorialInverses(fi,k+2) &&
      Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) *
      Int64Array::undef_seg(factorial_inverse,k+2,13)
    Ensure 0 <= __return && __return < MOD && __return == mod_normalize(affine_sum(cs,bs,k,last)) &&
      Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) * Int64Array::undef_seg(factorial_inverse,k+2,13)
*/
{
    long long values[MAX_K + 2], prefix[MAX_K + 3], suffix[MAX_K + 3];
    /*@ Inv Assert
    exists vs ps ss vz, k == k@pre && last == last@pre && constant == constant@pre && decrease == decrease@pre &&
    1 <= k && k <= 10 && 0 <= last && last <= 1000000000 &&
    Zlength(cs) == 10 && Zlength(bs) == 10 && Zlength(fi) == k+2 &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,cs,0) && Znth(a,cs,0) <= 1000000000 && 0 <= Znth(a,bs,0) && Znth(a,bs,0) <= 500000) &&
    FactorialInverses(fi,k+2) &&
    0 <= z && z <= 13 && ((z <= 12 && vz == z) || (z == 13 && vz == 12)) &&
    Zlength(vs) == vz && Zlength(ps) == z && Zlength(ss) == z &&
    Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::seg((long long *)&values,0,vz,vs) *
    Int64Array::undef_seg((long long *)&values,vz,12) * Int64Array::seg((long long *)&prefix,0,z,ps) *
    Int64Array::undef_seg((long long *)&prefix,z,13) * Int64Array::seg((long long *)&suffix,0,z,ss) * Int64Array::undef_seg((long long *)&suffix,z,13)
*/
    for (int z = 0; z < MAX_K + 3; z = z + 1) {
        if (z < MAX_K + 2) values[z] = 0;
        prefix[z] = 0;
        suffix[z] = 0;
    }
    int degree = k + 1;
    long long total = 0;
    /*@ Inv Assert
    exists vs ps ss, k == k@pre && last == last@pre && constant == constant@pre && decrease == decrease@pre &&
    1 <= k && k <= 10 && degree == k+1 && 0 <= last && last <= 1000000000 &&
    Zlength(cs) == 10 && Zlength(bs) == 10 && Zlength(fi) == k+2 &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,cs,0) && Znth(a,cs,0) <= 1000000000 && 0 <= Znth(a,bs,0) && Znth(a,bs,0) <= 500000) &&
    FactorialInverses(fi,k+2) &&
    0 <= t && t <= degree+1 && 0 <= total && total < MOD &&
    total == mod_normalize(affine_sum(cs,bs,k,t-1)) &&
    Zlength(vs) == 12 && Zlength(ps) == 13 && Zlength(ss) == 13 && (forall (a: Z), 0 <= a &&
    a < t => Znth(a,vs,0) == mod_normalize(affine_sum(cs,bs,k,a)) && 0 <= Znth(a,vs,0) && Znth(a,vs,0) < MOD) &&
    Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&values,12,vs) *
    Int64Array::full((long long *)&prefix,13,ps) * Int64Array::full((long long *)&suffix,13,ss)
*/
    for (int t = 0; t <= degree; t = t + 1) {
        long long product = 1;
        /*@ Inv Assert
    exists vs ps ss, k == k@pre && last == last@pre && constant == constant@pre && decrease == decrease@pre &&
    1 <= k && k <= 10 && degree == k+1 && 0 <= last && last <= 1000000000 &&
    Zlength(cs) == 10 && Zlength(bs) == 10 && Zlength(fi) == k+2 &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,cs,0) && Znth(a,cs,0) <= 1000000000 && 0 <= Znth(a,bs,0) && Znth(a,bs,0) <= 500000) &&
    FactorialInverses(fi,k+2) &&
    0 <= t && t <= degree && 0 <= j && j <= k &&
    0 <= total && total < MOD && total == mod_normalize(affine_sum(cs,bs,k,t-1)) &&
    0 <= product && product < MOD && product == mod_normalize(affine_product(cs,bs,t,j)) &&
    Zlength(vs) == 12 && Zlength(ps) == 13 && Zlength(ss) == 13 && (forall (a: Z), 0 <= a &&
    a < t => Znth(a,vs,0) == mod_normalize(affine_sum(cs,bs,k,a)) && 0 <= Znth(a,vs,0) && Znth(a,vs,0) < MOD) &&
    Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&values,12,vs) *
    Int64Array::full((long long *)&prefix,13,ps) * Int64Array::full((long long *)&suffix,13,ss)
*/

    for (int j = 0; j < k; j = j + 1) {
            long long factor = (constant[j] - decrease[j] * t) % MOD;
            if (factor < 0) factor = factor + MOD;
            product = product * factor % MOD;
        }
        total = (total + product) % MOD;
        values[t] = total;
    }
    if (last <= degree) return values[last];
    prefix[0] = 1;
    suffix[degree + 1] = 1;
    /*@ Inv Assert
    exists vs ps ss, k == k@pre && last == last@pre && constant == constant@pre && decrease == decrease@pre &&
    1 <= k && k <= 10 && degree == k+1 && 0 <= last && last <= 1000000000 &&
    Zlength(cs) == 10 && Zlength(bs) == 10 && Zlength(fi) == k+2 &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,cs,0) && Znth(a,cs,0) <= 1000000000 && 0 <= Znth(a,bs,0) && Znth(a,bs,0) <= 500000) &&
    FactorialInverses(fi,k+2) && 0 <= total && total < MOD && total == mod_normalize(affine_sum(cs,bs,k,degree)) &&
    Zlength(vs) == 12 && Zlength(ps) == 13 && Zlength(ss) == 13 && (forall (a: Z), 0 <= a && a <= degree => 0 <= Znth(a,vs,0) &&
    Znth(a,vs,0) < MOD && Znth(a,vs,0) == mod_normalize(affine_sum(cs,bs,k,a))) &&
    Znth(degree+1,ss,0) == 1 && degree < last && 0 <= i && i <= degree+1 && Zlength(ps) == 13 &&
    (forall (a: Z), 0 <= a && a <= i => 0 <= Znth(a,ps,0) && Znth(a,ps,0) < MOD && Znth(a,ps,0) == interpolation_product(last,0,a) % MOD) &&
    Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&values,12,vs) *
    Int64Array::full((long long *)&prefix,13,ps) * Int64Array::full((long long *)&suffix,13,ss)
*/
    for (int i = 0; i <= degree; i = i + 1)
        prefix[i + 1] = prefix[i] * (last - i) % MOD;
    /*@ Inv Assert
    exists vs ps ss, k == k@pre && last == last@pre && constant == constant@pre && decrease == decrease@pre &&
    1 <= k && k <= 10 && degree == k+1 && 0 <= last && last <= 1000000000 &&
    Zlength(cs) == 10 && Zlength(bs) == 10 && Zlength(fi) == k+2 &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,cs,0) && Znth(a,cs,0) <= 1000000000 && 0 <= Znth(a,bs,0) && Znth(a,bs,0) <= 500000) &&
    FactorialInverses(fi,k+2) && 0 <= total && total < MOD && total == mod_normalize(affine_sum(cs,bs,k,degree)) &&
    Zlength(vs) == 12 && Zlength(ps) == 13 && Zlength(ss) == 13 && (forall (a: Z), 0 <= a && a <= degree => 0 <= Znth(a,vs,0) &&
    Znth(a,vs,0) < MOD && Znth(a,vs,0) == mod_normalize(affine_sum(cs,bs,k,a))) &&
    Zlength(ps) == 13 && (forall (a: Z), 0 <= a && a <= degree+1 => 0 <= Znth(a,ps,0) && Znth(a,ps,0) < MOD && Znth(a,ps,0) == interpolation_product(last,0,a) % MOD) &&
    degree < last && -1 <= i && i <= degree && Zlength(ss) == 13 &&
    (forall (a: Z), i+1 <= a && a <= degree+1 => 0 <= Znth(a,ss,0) && Znth(a,ss,0) < MOD && Znth(a,ss,0) == interpolation_product(last,a,degree+1) % MOD) &&
    Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&values,12,vs) * Int64Array::full((long long *)&prefix,13,ps) *
    Int64Array::full((long long *)&suffix,13,ss)
*/
    for (int i = degree; i >= 0; i = i - 1)
        suffix[i] = suffix[i + 1] * (last - i) % MOD;
    long long answer = 0;
    /*@ Inv Assert
    exists vs ps ss, k == k@pre && last == last@pre && constant == constant@pre && decrease == decrease@pre &&
    1 <= k && k <= 10 && degree == k+1 && 0 <= last && last <= 1000000000 &&
    Zlength(cs) == 10 && Zlength(bs) == 10 && Zlength(fi) == k+2 &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,cs,0) && Znth(a,cs,0) <= 1000000000 && 0 <= Znth(a,bs,0) && Znth(a,bs,0) <= 500000) &&
    FactorialInverses(fi,k+2) && 0 <= total && total < MOD && total == mod_normalize(affine_sum(cs,bs,k,degree)) &&
    Zlength(vs) == 12 && Zlength(ps) == 13 && Zlength(ss) == 13 && (forall (a: Z), 0 <= a && a <= degree => 0 <= Znth(a,vs,0) && Znth(a,vs,0) < MOD &&
    Znth(a,vs,0) == mod_normalize(affine_sum(cs,bs,k,a))) &&
    Zlength(ps) == 13 && (forall (a: Z), 0 <= a && a <= degree+1 => 0 <= Znth(a,ps,0) && Znth(a,ps,0) < MOD && Znth(a,ps,0) == interpolation_product(last,0,a) % MOD) &&
    Zlength(ss) == 13 && (forall (a: Z), 0 <= a && a <= degree+1 => 0 <= Znth(a,ss,0) && Znth(a,ss,0) < MOD && Znth(a,ss,0) == interpolation_product(last,a,degree+1) % MOD) &&
    degree < last && 0 <= i && i <= degree+1 && 0 <= answer && answer < MOD &&
    answer == mod_normalize(interpolation_sum(vs,fi,degree,last,i)) &&
    Int64Array::full(constant,10,cs) * Int64Array::full(decrease,10,bs) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&values,12,vs) * Int64Array::full((long long *)&prefix,13,ps) *
    Int64Array::full((long long *)&suffix,13,ss)
*/
    for (int i = 0; i <= degree; i = i + 1) {
        long long term = values[i] * prefix[i] % MOD * suffix[i + 1] % MOD;
        term = term * factorial_inverse[i] % MOD * factorial_inverse[degree - i] % MOD;
        if ((degree - i) % 2 != 0) answer = (answer - term + MOD) % MOD;
        else answer = (answer + term) % MOD;
    }
    return answer;
}

long long total_steps(int n, int k, const long long width[],
                     const int dimension[], const int movement[])
/*@ With (ws: list Z) (ds: list Z) (ms: list Z)
    Require 1 <= n && n <= 500000 && 1 <= k && k <= 10 &&
      Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
      (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
      (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
      Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::undef_full(factorial_inverse,13)
    Ensure WalkSpec(ws,ds,ms,n,__return) &&
      Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::undef_full(factorial_inverse,13)
*/
{
    long long delta[MAX_K], low[MAX_K], high[MAX_K];
    /*@ Inv Assert
    exists dd ll hh, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    0 <= j && j <= 10 && Zlength(dd) == j && Zlength(ll) == j && Zlength(hh) == j &&
    (forall (a: Z), 0 <= a && a < j => Znth(a,dd,0) == 0 && Znth(a,ll,0) == 0 && Znth(a,hh,0) == 0) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::undef_full(factorial_inverse,13) *
    Int64Array::seg((long long *)&delta,0,j,dd) * Int64Array::undef_seg((long long *)&delta,j,10) * Int64Array::seg((long long *)&low,0,j,ll) *
    Int64Array::undef_seg((long long *)&low,j,10) * Int64Array::seg((long long *)&high,0,j,hh) * Int64Array::undef_seg((long long *)&high,j,10)
*/
    for (int j = 0; j < MAX_K; j = j + 1) {
        delta[j] = 0;
        low[j] = 0;
        high[j] = 0;
    }
    /*@ Inv Assert
    exists dd ll hh, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    0 <= i && i <= n && Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 &&
    WalkExtrema(ds,ms,n,i,10,dd,ll,hh) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::undef_full(factorial_inverse,13)
*/
    for (int i = 0; i < n; i = i + 1) {
        int j = dimension[i] - 1;
        /*@ Assert
    exists dd ll hh, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    0 <= i && i < n && 0 <= j && j < k && j == Znth(i,ds,0)-1 && Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 &&
    WalkExtrema(ds,ms,n,i,10,dd,ll,hh) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::undef_full(factorial_inverse,13)
*/
        delta[j] = delta[j] + movement[i];
        if (delta[j] < low[j]) low[j] = delta[j];
        if (delta[j] > high[j]) high[j] = delta[j];
    }
    int stationary = 1, survivors = 1;
    /*@ Inv Assert
    exists dd ll hh, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 && WalkExtrema(ds,ms,n,n,10,dd,ll,hh) &&
    0 <= j && j <= k &&
    0 <= stationary && stationary <= 1 && 0 <= survivors && survivors <= 1 &&
    WalkFlags(ws,dd,ll,hh,j,stationary,survivors) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::undef_full(factorial_inverse,13)
*/
    for (int j = 0; j < k; j = j + 1) {
        if (delta[j]) stationary = 0;
        if (high[j] - low[j] >= width[j]) survivors = 0;
    }
    if (stationary && survivors) return -1;
    long long factorial = 1;
    factorial_inverse[0] = 1;
    /*@ Inv Assert
    exists dd ll hh fi, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 && WalkExtrema(ds,ms,n,n,10,dd,ll,hh) &&
    0 <= stationary && stationary <= 1 && 0 <= survivors && survivors <= 1 &&
    WalkFlags(ws,dd,ll,hh,k,stationary,survivors) &&
    stationary + survivors <= 1 &&
    1 <= i && i <= k+2 && Zlength(fi) == i && 0 <= factorial && factorial < MOD && factorial == small_factorial(i-1) % MOD &&
    FactorialInverses(fi,i) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::full(factorial_inverse,i,fi) *
    Int64Array::undef_seg(factorial_inverse,i,13)
*/
    for (int i = 1; i <= k + 1; i = i + 1) {
        factorial = factorial * i % MOD;
        factorial_inverse[i] = mod_power(factorial, MOD - 2);
    }
    long long position[MAX_K], prefix_low[MAX_K], prefix_high[MAX_K];
    /*@ Inv Assert
    exists dd ll hh fi pp pl ph, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 && WalkExtrema(ds,ms,n,n,10,dd,ll,hh) &&
    0 <= stationary && stationary <= 1 && 0 <= survivors && survivors <= 1 &&
    WalkFlags(ws,dd,ll,hh,k,stationary,survivors) &&
    stationary + survivors <= 1 &&
    Zlength(fi) == k+2 && FactorialInverses(fi,k+2) && 0 <= factorial && factorial < MOD && factorial == small_factorial(k+1) % MOD &&
    0 <= j && j <= 10 && Zlength(pp) == j && Zlength(pl) == j && Zlength(ph) == j &&
    (forall (a: Z), 0 <= a && a < j => Znth(a,pp,0) == 0 && Znth(a,pl,0) == 0 && Znth(a,ph,0) == 0) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::seg((long long *)&position,0,j,pp) * Int64Array::undef_seg((long long *)&position,j,10) *
    Int64Array::seg((long long *)&prefix_low,0,j,pl) * Int64Array::undef_seg((long long *)&prefix_low,j,10) * Int64Array::seg((long long *)&prefix_high,0,j,ph) *
    Int64Array::undef_seg((long long *)&prefix_high,j,10)
*/
    for (int j = 0; j < MAX_K; j = j + 1) {
        position[j] = 0;
        prefix_low[j] = 0;
        prefix_high[j] = 0;
    }
    long long answer = 0;
    /*@ Inv Assert
    exists dd ll hh fi pp pl ph, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 && WalkExtrema(ds,ms,n,n,10,dd,ll,hh) &&
    0 <= stationary && stationary <= 1 && 0 <= survivors && survivors <= 1 &&
    WalkFlags(ws,dd,ll,hh,k,stationary,survivors) &&
    stationary + survivors <= 1 &&
    Zlength(fi) == k+2 && FactorialInverses(fi,k+2) && 0 <= factorial && factorial < MOD && factorial == small_factorial(k+1) % MOD &&
    Zlength(pp) == 10 && Zlength(pl) == 10 && Zlength(ph) == 10 && WalkExtrema(ds,ms,n,r,10,pp,pl,ph) &&
    0 <= r && r <= n && 0 <= answer && answer < MOD && answer == walk_residue_sum(ws,ds,ms,n,r) % MOD &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&position,10,pp) * Int64Array::full((long long *)&prefix_low,10,pl) *
    Int64Array::full((long long *)&prefix_high,10,ph)
*/
    for (int r = 0; r < n; r = r + 1) {
        long long first_cycle = 1, constant[MAX_K], decrease[MAX_K];
        long long last = 1000000000LL;
        int valid = survivors;
        /*@ Inv Assert
    exists dd ll hh fi pp pl ph cs bs, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 && WalkExtrema(ds,ms,n,n,10,dd,ll,hh) &&
    0 <= stationary && stationary <= 1 && 0 <= survivors && survivors <= 1 &&
    WalkFlags(ws,dd,ll,hh,k,stationary,survivors) &&
    stationary + survivors <= 1 &&
    Zlength(fi) == k+2 && FactorialInverses(fi,k+2) && 0 <= factorial && factorial < MOD && factorial == small_factorial(k+1) % MOD &&
    Zlength(pp) == 10 && Zlength(pl) == 10 && Zlength(ph) == 10 && WalkExtrema(ds,ms,n,r,10,pp,pl,ph) &&
    0 <= r && r <= n && 0 <= answer && answer < MOD && answer == walk_residue_sum(ws,ds,ms,n,r) % MOD &&
    r < n && first_cycle == 1 && last == 1000000000 && valid == survivors &&
    0 <= z && z <= 10 && Zlength(cs) == z && Zlength(bs) == z &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&position,10,pp) * Int64Array::full((long long *)&prefix_low,10,pl) *
    Int64Array::full((long long *)&prefix_high,10,ph) * Int64Array::seg((long long *)&constant,0,z,cs) *
    Int64Array::undef_seg((long long *)&constant,z,10) * Int64Array::seg((long long *)&decrease,0,z,bs) * Int64Array::undef_seg((long long *)&decrease,z,10)
*/
        for (int z = 0; z < MAX_K; z = z + 1) {
            constant[z] = 0;
            decrease[z] = 0;
        }
        /*@ Inv Assert
    exists dd ll hh fi pp pl ph cs bs, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 && WalkExtrema(ds,ms,n,n,10,dd,ll,hh) &&
    0 <= stationary && stationary <= 1 && 0 <= survivors && survivors <= 1 &&
    WalkFlags(ws,dd,ll,hh,k,stationary,survivors) &&
    stationary + survivors <= 1 &&
    Zlength(fi) == k+2 && FactorialInverses(fi,k+2) && 0 <= factorial && factorial < MOD && factorial == small_factorial(k+1) % MOD &&
    Zlength(pp) == 10 && Zlength(pl) == 10 && Zlength(ph) == 10 && WalkExtrema(ds,ms,n,r,10,pp,pl,ph) &&
    0 <= r && r <= n && 0 <= answer && answer < MOD && answer == walk_residue_sum(ws,ds,ms,n,r) % MOD &&
    r < n && 0 <= j && j <= k && Zlength(cs) == 10 && Zlength(bs) == 10 &&
    0 <= first_cycle && first_cycle < MOD && first_cycle == walk_survival_count(ws,ds,ms,n,r,j) % MOD &&
    WalkFactors(ws,ds,ms,n,r,j,cs,bs) && WalkHorizon(cs,bs,j,survivors,valid,last) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&position,10,pp) * Int64Array::full((long long *)&prefix_low,10,pl) *
    Int64Array::full((long long *)&prefix_high,10,ph) * Int64Array::full((long long *)&constant,10,cs) * Int64Array::full((long long *)&decrease,10,bs)
*/
        for (int j = 0; j < k; j = j + 1) {
            long long length = width[j] - (prefix_high[j] - prefix_low[j]);
            if (length <= 0) first_cycle = 0;
            else first_cycle = first_cycle * length % MOD;
            long long extra = 0;
            if (delta[j] > 0) extra = prefix_high[j] + delta[j] - high[j];
            if (delta[j] < 0) extra = low[j] - prefix_low[j] - delta[j];
            if (extra < 0) extra = 0;
            constant[j] = width[j] - (high[j] - low[j]) - extra;
            if (delta[j] < 0) decrease[j] = -delta[j];
            else decrease[j] = delta[j];
            if (constant[j] <= 0) valid = 0;
            else if (decrease[j]) {
                long long bound = (constant[j] - 1) / decrease[j];
                if (bound < last) last = bound;
            }
        }
        answer = (answer + first_cycle) % MOD;
        if (valid) answer = (answer + sum_products(k, (long long *)&constant, (long long *)&decrease, last)) % MOD;
        int j = dimension[r] - 1;
        /*@ Assert
    exists dd ll hh fi pp pl ph cs bs, n == n@pre && k == k@pre && width == width@pre && dimension == dimension@pre && movement == movement@pre &&
    1 <= n && n <= 500000 && 1 <= k && k <= 10 && Zlength(ws) == k && Zlength(ds) == n && Zlength(ms) == n &&
    (forall (a: Z), 0 <= a && a < k => 1 <= Znth(a,ws,0) && Znth(a,ws,0) <= 1000000000) &&
    (forall (a: Z), 0 <= a && a < n => 1 <= Znth(a,ds,0) && Znth(a,ds,0) <= k && (Znth(a,ms,0) == -1 || Znth(a,ms,0) == 1)) &&
    Zlength(dd) == 10 && Zlength(ll) == 10 && Zlength(hh) == 10 && WalkExtrema(ds,ms,n,n,10,dd,ll,hh) &&
    0 <= stationary && stationary <= 1 && 0 <= survivors && survivors <= 1 &&
    WalkFlags(ws,dd,ll,hh,k,stationary,survivors) &&
    stationary + survivors <= 1 &&
    Zlength(fi) == k+2 && FactorialInverses(fi,k+2) && 0 <= factorial && factorial < MOD && factorial == small_factorial(k+1) % MOD &&
    Zlength(pp) == 10 && Zlength(pl) == 10 && Zlength(ph) == 10 && WalkExtrema(ds,ms,n,r,10,pp,pl,ph) &&
    0 <= r && r < n && 0 <= j && j < k && j == Znth(r,ds,0)-1 && 0 <= answer && answer < MOD && answer == walk_residue_sum(ws,ds,ms,n,r+1) % MOD &&
    Zlength(cs) == 10 && Zlength(bs) == 10 && 0 <= first_cycle && first_cycle < MOD && WalkHorizon(cs,bs,k,survivors,valid,last) &&
    Int64Array::full(width,k,ws) * IntArray::full(dimension,n,ds) * IntArray::full(movement,n,ms) * Int64Array::full((long long *)&delta,10,dd) *
    Int64Array::full((long long *)&low,10,ll) * Int64Array::full((long long *)&high,10,hh) * Int64Array::full(factorial_inverse,k+2,fi) *
    Int64Array::undef_seg(factorial_inverse,k+2,13) * Int64Array::full((long long *)&position,10,pp) * Int64Array::full((long long *)&prefix_low,10,pl) *
    Int64Array::full((long long *)&prefix_high,10,ph) * Int64Array::full((long long *)&constant,10,cs) * Int64Array::full((long long *)&decrease,10,bs)
*/
        position[j] = position[j] + movement[r];
        if (position[j] < prefix_low[j]) prefix_low[j] = position[j];
        if (position[j] > prefix_high[j]) prefix_high[j] = position[j];
    }
    return answer;
}
