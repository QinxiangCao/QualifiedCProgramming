#include "int_array_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14636.p14636_lib */
/*@ Extern
(optimal_pricing_count : list Z -> Z -> Z -> Prop)
(Permutation : list Z -> list Z -> Prop)
(decreasing : list Z -> Prop)


(sale_modpow : Z -> Z -> Z)
(sale_factorials : list Z -> Z -> Prop)
(sale_powers : list Z -> Z -> Prop)
(sale_inverse_factorials : list Z -> Z -> Z -> Prop)
(sale_bad_prefix : list Z -> Z -> Z -> Z -> Z)
*/
int sale_power(int base, int exponent)
/*@ With b e
 Require base==b && exponent==e && 0<=base && base<998244353 && 0<=exponent && exponent<=998244351
 Ensure __return==sale_modpow(b,e) && 0<=__return && __return<998244353 */
{
    int result = 1;
    /*@ Inv Assert
        0<=base && base<998244353 && 0<=exponent && exponent<=998244351 &&
        0<=result && result<998244353 &&
        (result*sale_modpow(base,exponent))%998244353==sale_modpow(b,e)
    */
    while (exponent > 0) {
        if (exponent % 2 == 1)
            result = (long long)result * base % 998244353;
        base = (long long)base * base % 998244353;
        exponent = exponent / 2;
    }
    return result;
}
int sale_count(int n, int m, int *a, int *fac, int *invfac, int *power)
/*@ With original oldfac oldinv oldpower
 Require (forall (v:Z), 0<=v && v<n => 1<=Znth(v,original,0) && Znth(v,original,0)<=1000000000) && 1<=n && n<=5000 && 1<=m && m<=2*n-1 &&
 IntArray::full(a,n,original) * IntArray::full(fac,n+1,oldfac) * IntArray::full(invfac,n+1,oldinv) * IntArray::full(power,n+1,oldpower)
 Ensure exists values fs gs ps,
 Permutation(original,values) && optimal_pricing_count(original,m,__return) && 0<=__return && __return<998244353 &&
 IntArray::full(a,n,values) * IntArray::full(fac,n+1,fs) * IntArray::full(invfac,n+1,gs) * IntArray::full(power,n+1,ps) */
{
    {
        int s = 0;
        /*@ Inv Assert exists values fs gs ps,
            n==n@pre && m==m@pre && a==a@pre && fac==fac@pre && invfac==invfac@pre && power==power@pre &&
            1<=n && n<=5000 && 1<=m && m<=2*n-1 && 0<=s && s<=n && Permutation(original,values) &&
            (forall (v:Z), 0<=v && v<n => 1<=Znth(v,values,0) && Znth(v,values,0)<=1000000000) &&
            decreasing(sublist(0,s,values)) &&
            (forall (x:Z) (y:Z), 0<=x && x<s && s<=y && y<n => Znth(y,values,0)<=Znth(x,values,0)) &&
            IntArray::full(a,n,values) *
            IntArray::full(fac,n+1,fs) *
            IntArray::full(invfac,n+1,gs) *
            IntArray::full(power,n+1,ps)
        */
        while (s < n) {
            int q = s + 1;
            int pick = s;
            /*@ Inv Assert exists values fs gs ps,
                n==n@pre && m==m@pre && a==a@pre && fac==fac@pre && invfac==invfac@pre &&
                power==power@pre &&
                1<=n && n<=5000 && 1<=m && m<=2*n-1 && 0<=s && s<n && s+1<=q && q<=n &&
                s<=pick && pick<q &&
                Permutation(original,values) &&
                (forall (v:Z), 0<=v && v<n => 1<=Znth(v,values,0) && Znth(v,values,0)<=1000000000) &&
                decreasing(sublist(0,s,values)) &&
                (forall (x:Z) (y:Z), 0<=x && x<s && s<=y && y<n => Znth(y,values,0)<=Znth(x,values,0)) &&
                (forall (x:Z), s<=x && x<q => Znth(x,values,0)<=Znth(pick,values,0)) &&
                IntArray::full(a,n,values) *
                IntArray::full(fac,n+1,fs) *
                IntArray::full(invfac,n+1,gs) *
                IntArray::full(power,n+1,ps)
            */
            while (q < n) {
                if (a[q] > a[pick])
                    pick = q;
                q = q + 1;
            }
            int tmp = a[s];
            a[s] = a[pick];
            a[pick] = tmp;
            s = s + 1;
        }
    }
    fac[0] = 1;
    power[0] = 1;
    {
        int t = 1;
        /*@ Inv Assert exists values fs gs ps,
            n==n@pre && m==m@pre && a==a@pre && fac==fac@pre && invfac==invfac@pre && power==power@pre &&
            1<=n && n<=5000 && 1<=m && m<=2*n-1 && 1<=t && t<=n+1 && Permutation(original,values) &&
            (forall (v:Z), 0<=v && v<n => 1<=Znth(v,values,0) && Znth(v,values,0)<=1000000000) &&
            (forall (v:Z), 0<=v && v<t => 0<=Znth(v,fs,0) && Znth(v,fs,0)<998244353) &&
            (forall (v:Z), 0<=v && v<t => 0<=Znth(v,ps,0) && Znth(v,ps,0)<998244353) &&
            decreasing(values) && sale_factorials(fs,t) && sale_powers(ps,t) &&
            IntArray::full(a,n,values) *
            IntArray::full(fac,n+1,fs) *
            IntArray::full(invfac,n+1,gs) *
            IntArray::full(power,n+1,ps)
        */
        while (t <= n) {
            fac[t] = (long long)fac[t - 1] * t % 998244353;
            power[t] = (long long)power[t - 1] * 2 % 998244353;
            t = t + 1;
        }
    }
    invfac[n] = sale_power(fac[n], 998244351);
    {
        int u = n;
        /*@ Inv Assert exists values fs gs ps,
            n==n@pre && m==m@pre && a==a@pre && fac==fac@pre && invfac==invfac@pre && power==power@pre &&
            1<=n && n<=5000 && 1<=m && m<=2*n-1 && 0<=u && u<=n && Permutation(original,values) &&
            (forall (v:Z), 0<=v && v<n => 1<=Znth(v,values,0) && Znth(v,values,0)<=1000000000) &&
            (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,fs,0) && Znth(v,fs,0)<998244353) &&
            (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,ps,0) && Znth(v,ps,0)<998244353) &&
            (forall (v:Z), u<=v && v<n+1 => 0<=Znth(v,gs,0) && Znth(v,gs,0)<998244353) &&
            decreasing(values) && sale_factorials(fs,n+1) && sale_powers(ps,n+1) &&
            sale_inverse_factorials(gs,u,n+1) &&
            IntArray::full(a,n,values) *
            IntArray::full(fac,n+1,fs) *
            IntArray::full(invfac,n+1,gs) *
            IntArray::full(power,n+1,ps)
        */
        while (u > 0) {
            invfac[u - 1] = (long long)invfac[u] * u % 998244353;
            u = u - 1;
        }
    }
    int bad = 0;
    int i = 0;
    /*@ Inv Assert exists values fs gs ps,
        n==n@pre && m==m@pre && a==a@pre && fac==fac@pre && invfac==invfac@pre && power==power@pre &&
        1<=n && n<=5000 && 1<=m && m<=2*n-1 && 0<=i && i<=n && 0<=bad && bad<998244353 &&
        Permutation(original,values) &&
        (forall (v:Z), 0<=v && v<n => 1<=Znth(v,values,0) && Znth(v,values,0)<=1000000000) &&
        (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,fs,0) && Znth(v,fs,0)<998244353) &&
        (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,gs,0) && Znth(v,gs,0)<998244353) &&
        (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,ps,0) && Znth(v,ps,0)<998244353) &&
        decreasing(values) && sale_factorials(fs,n+1) && sale_powers(ps,n+1) &&
        sale_inverse_factorials(gs,0,n+1) && bad==sale_bad_prefix(values,m,i,i+1) &&
        IntArray::full(a,n,values) *
        IntArray::full(fac,n+1,fs) *
        IntArray::full(invfac,n+1,gs) *
        IntArray::full(power,n+1,ps)
    */
    while (i < n) {
        int r = m - i - 2;
        if (r >= 0) {
            int j = i + 1;
            int boundary = n;
            /*@ Inv Assert exists values fs gs ps,
                n==n@pre && m==m@pre && a==a@pre && fac==fac@pre && invfac==invfac@pre &&
                power==power@pre &&
                1<=n && n<=5000 && 1<=m && m<=2*n-1 && 0<=i && i<n && r==m-i-2 && 0<=r && r<=2*n &&
                i+1<=j && j<=n && 0<=boundary && boundary<=n && 0<=bad && bad<998244353 &&
                Permutation(original,values) &&
                (forall (v:Z), 0<=v && v<n => 1<=Znth(v,values,0) && Znth(v,values,0)<=1000000000) &&
                (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,fs,0) && Znth(v,fs,0)<998244353) &&
                (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,gs,0) && Znth(v,gs,0)<998244353) &&
                (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,ps,0) && Znth(v,ps,0)<998244353) &&
                decreasing(values) && sale_factorials(fs,n+1) && sale_powers(ps,n+1) &&
                sale_inverse_factorials(gs,0,n+1) && bad==sale_bad_prefix(values,m,i,j) &&
                (forall (x:Z), boundary<=x && x<n =>
                    Znth(x,values,0)+Znth(j-1,values,0)<Znth(i,values,0)) &&
                IntArray::full(a,n,values) *
                IntArray::full(fac,n+1,fs) *
                IntArray::full(invfac,n+1,gs) *
                IntArray::full(power,n+1,ps)
            */
            while (j < n) {
                if (a[i] > a[j] && 2 * a[j] > a[i]) {
                    /*@ Inv Assert exists values fs gs ps,
                        n==n@pre && m==m@pre && a==a@pre && fac==fac@pre && invfac==invfac@pre &&
                        power==power@pre &&
                        1<=n && n<=5000 && 1<=m && m<=2*n-1 && 0<=i && i<n && r==m-i-2 &&
                        0<=r && r<=2*n &&
                        i+1<=j && j<n && j+1<=boundary && boundary<=n && 0<=bad && bad<998244353 &&
                        Permutation(original,values) &&
                        (forall (v:Z), 0<=v && v<n =>
                            1<=Znth(v,values,0) && Znth(v,values,0)<=1000000000) &&
                        (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,fs,0) && Znth(v,fs,0)<998244353) &&
                        (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,gs,0) && Znth(v,gs,0)<998244353) &&
                        (forall (v:Z), 0<=v && v<n+1 => 0<=Znth(v,ps,0) && Znth(v,ps,0)<998244353) &&
                        decreasing(values) && sale_factorials(fs,n+1) && sale_powers(ps,n+1) &&
                        sale_inverse_factorials(gs,0,n+1) && bad==sale_bad_prefix(values,m,i,j) &&
                        Znth(i,values,0)>Znth(j,values,0) && 2*Znth(j,values,0)>Znth(i,values,0) &&
                        (forall (x:Z), boundary<=x && x<n =>
                            Znth(x,values,0)+Znth(j,values,0)<Znth(i,values,0)) &&
                        IntArray::full(a,n,values) *
                        IntArray::full(fac,n+1,fs) *
                        IntArray::full(invfac,n+1,gs) *
                        IntArray::full(power,n+1,ps)
                    */
                    while (boundary > j + 1 && a[boundary - 1] + a[j] < a[i])
                        boundary = boundary - 1;
                    if (r <= j - 1) {
                        int ways = (long long)fac[j - 1] * invfac[r] % 998244353;
                        ways = (long long)ways * invfac[j - 1 - r] % 998244353;
                        int term = (long long)ways * power[n - boundary] % 998244353;
                        bad = (bad + term) % 998244353;
                    }
                }
                j = j + 1;
            }
        }
        i = i + 1;
    }
    return (power[n] + 998244353 - bad) % 998244353;
}
