#define LIMIT 1048576
/*@ Extern
 (Znth : {A} -> Z -> list A -> A -> A)
 (Zlength : {A} -> list A -> Z)
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (repeat_Z : {A} -> A -> Z -> list A)
 (IntArray::full : Z -> Z -> list Z -> Assertion)
 (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::undef_full : Z -> Z -> Assertion)
 (IntArray::undef_seg : Z -> Z -> Z -> Assertion)
 (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
 (CharArray::full : Z -> Z -> list Z -> Assertion)
 (CharArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (CharArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (CharacterParity : list Z -> Z -> Z)
 (OddCharacters : list Z -> Z)
 (StringMatchingSpec : list Z -> Z -> Prop)
 (CompletedDecompositions : list Z -> Z -> Z -> Z)
 (PrefixChoices : list Z -> Z -> Z -> Z)
 (PrefixMatch : list Z -> Z -> Z -> Prop)
 (LongestPrefix : list Z -> Z -> Z -> Prop)
 (RepeatedPrefix : list Z -> Z -> Z -> Prop)
 (ZPrefixTable : list Z -> list Z -> Z -> Prop)
 (SuffixOddTable : list Z -> list Z -> Z -> Prop)
 (CharacterParities : list Z -> list Z -> Prop)
 (PrefixChoiceCounts : list Z -> list Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7114.stringmatch_lib */
/*@ include strategies "../../../../verification/builtin/common.strategies" */
/*@ include strategies "../../../../verification/builtin/int_array.strategies" */
/*@ include strategies "../../../../verification/builtin/char_array.strategies" */
void build_z(const char s[], int n, int z[])
/*@ With (l : list Z)
 Require 1 <= n && n <= LIMIT && Zlength(l) == n &&
   (forall (t : Z), (0 <= t && t < n) =>
       (97 <= l[t] && l[t] <= 122)) &&
   CharArray::full(s,n,l) * IntArray::undef_full(z,n)
 Ensure exists zz,
   Zlength(l) == n && Zlength(zz) == n &&
   ZPrefixTable(l,zz,n) &&
   CharArray::full(s,n,l) * IntArray::full(z,n,zz)
*/
{
    int left = 0;
    int right = 0;
    z[0] = n;
    /*@ Inv Assert exists zz,
      s == s@pre && n == n@pre && z == z@pre && 1 <= n && n <= LIMIT &&
      Zlength(l) == n && Zlength(zz) == i &&
      1 <= i && i <= n && 0 <= left && left < i && 0 <= right && right <= n &&
      (left == 0 => right == 0) &&
      (0 < left => right == left + zz[left]) &&
      (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
      ZPrefixTable(l,zz,i) &&
      CharArray::full(s,n,l) * IntArray::full(z,i,zz) * IntArray::undef_seg(z,i,n)
    */
    for (int i = 1; i < n; i = i + 1) {
        z[i] = 0;
        if (i < right) {
            z[i] = z[i - left];
            if (z[i] > right - i) {
                z[i] = right - i;
            }
        }
        /*@ Inv Assert exists zz,
          s == s@pre && n == n@pre && z == z@pre && 1 <= n && n <= LIMIT &&
          Zlength(l) == n && Zlength(zz) == i+1 &&
          1 <= i && i < n && 0 <= left && left < i && 0 <= right && right <= n &&
          (left == 0 => right == 0) &&
          (0 < left => right == left + zz[left]) &&
          0 <= zz[i] && zz[i] <= n-i &&
          PrefixMatch(l,i,zz[i]) &&
          (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
          ZPrefixTable(l,zz,i) &&
          CharArray::full(s,n,l) * IntArray::full(z,i+1,zz) * IntArray::undef_seg(z,i+1,n)
        */
        while (i + z[i] < n && s[z[i]] == s[i + z[i]]) {
            z[i] = z[i] + 1;
        }
        if (i + z[i] > right) {
            left = i;
            right = i + z[i];
        }
    }
}

long long count_decompositions(const char s[], int n, int z[], int suffix_odd[])
/*@ With (l : list Z)
 Require 1 <= n && n <= LIMIT && Zlength(l) == n &&
   (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
   CharArray::full(s,n,l) * IntArray::undef_full(z,n) * IntArray::undef_full(suffix_odd,n+1)
 Ensure exists zz ss,
   Zlength(l) == n && Zlength(zz) == n && Zlength(ss) == n+1 &&
   StringMatchingSpec(l,__return) &&
   CharArray::full(s,n,l) * IntArray::full(z,n,zz) *
   IntArray::full(suffix_odd,n+1,ss)
*/
{
    int parity[26];
    int odd = 0;
    /*@ Inv Assert
      s == s@pre && n == n@pre && z == z@pre && suffix_odd == suffix_odd@pre &&
      1 <= n && n <= LIMIT && odd == 0 && 0 <= j && j <= 26 &&
      Zlength(l) == n &&
      (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
      CharArray::full(s,n,l) * IntArray::undef_full(z,n) * IntArray::undef_full(suffix_odd,n+1) *
      IntArray::seg(parity,0,j,repeat_Z(0,j)) * IntArray::undef_seg(parity,j,26)
    */
    for (int j = 0; j < 26; j = j + 1) {
        parity[j] = 0;
    }
    build_z(s, n, z);
    suffix_odd[n] = 0;
    /*@ Inv Assert exists zz ss p,
      s == s@pre && n == n@pre && z == z@pre && suffix_odd == suffix_odd@pre &&
      1 <= n && n <= LIMIT && -1 <= i && i < n &&
      Zlength(l) == n && Zlength(zz) == n && Zlength(ss) == n-i && Zlength(p) == 26 &&
      0 <= odd && odd <= 26 && odd == OddCharacters(sublist(i+1,n,l)) &&
      (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
      ZPrefixTable(l,zz,n) &&
      SuffixOddTable(l,ss,i+1) &&
      CharacterParities(sublist(i+1,n,l),p) &&
      CharArray::full(s,n,l) * IntArray::full(z,n,zz) *
      IntArray::undef_seg(suffix_odd,0,i+1) * IntArray::seg(suffix_odd,i+1,n+1,ss) *
      IntArray::full(parity,26,p)
    */
    for (int i = n - 1; i >= 0; i = i - 1) {
        int c = s[i] - 'a';
        parity[c] = parity[c] ^ 1;
        if (parity[c]) {
            odd = odd + 1;
        } else {
            odd = odd - 1;
        }
        suffix_odd[i] = odd;
    }
    /*@ Inv Assert exists zz ss p,
      s == s@pre && n == n@pre && z == z@pre && suffix_odd == suffix_odd@pre &&
      1 <= n && n <= LIMIT && 0 <= odd && odd <= 26 && 0 <= j && j <= 26 &&
      Zlength(l) == n && Zlength(zz) == n && Zlength(ss) == n+1 && Zlength(p) == 26 &&
      (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
      ZPrefixTable(l,zz,n) &&
      SuffixOddTable(l,ss,0) &&
      (forall (c : Z), (0 <= c && c < j) => p[c] == 0) &&
      CharArray::full(s,n,l) * IntArray::full(z,n,zz) *
      IntArray::full(suffix_odd,n+1,ss) * IntArray::full(parity,26,p)
    */
    for (int j = 0; j < 26; j = j + 1) {
        parity[j] = 0;
    }
    int at_most[27];
    /*@ Inv Assert exists zz ss p,
      s == s@pre && n == n@pre && z == z@pre && suffix_odd == suffix_odd@pre &&
      1 <= n && n <= LIMIT && 0 <= odd && odd <= 26 && 0 <= j && j <= 27 &&
      Zlength(l) == n && Zlength(zz) == n && Zlength(ss) == n+1 && Zlength(p) == 26 &&
      (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
      ZPrefixTable(l,zz,n) &&
      SuffixOddTable(l,ss,0) &&
      (forall (c : Z), (0 <= c && c < 26) => p[c] == 0) &&
      CharArray::full(s,n,l) * IntArray::full(z,n,zz) *
      IntArray::full(suffix_odd,n+1,ss) *
      IntArray::full(parity,26,p) *
      IntArray::seg(at_most,0,j,repeat_Z(0,j)) *
      IntArray::undef_seg(at_most,j,27)
    */
    for (int j = 0; j < 27; j = j + 1) {
        at_most[j] = 0;
    }
    long long answer = 0;
    odd = 0;
    /*@ Inv Assert exists zz ss p a,
      s == s@pre && n == n@pre && z == z@pre && suffix_odd == suffix_odd@pre &&
      1 <= n && n <= LIMIT && 2 <= length && length <= n+1 &&
      Zlength(l) == n && Zlength(zz) == n && Zlength(ss) == n+1 && Zlength(p) == 26 && Zlength(a) == 27 &&
      0 <= odd && odd <= 26 && odd == OddCharacters(sublist(0,length-2,l)) &&
      0 <= answer && answer <= n*n*n && answer == CompletedDecompositions(l,length,0) &&
      (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
      ZPrefixTable(l,zz,n) &&
      SuffixOddTable(l,ss,0) &&
      CharacterParities(sublist(0,length-2,l),p) &&
      PrefixChoiceCounts(l,a,length-1,27) &&
      CharArray::full(s,n,l) * IntArray::full(z,n,zz) *
      IntArray::full(suffix_odd,n+1,ss) *
      IntArray::full(parity,26,p) * IntArray::full(at_most,27,a)
    */
    for (int length = 2; length < n; length = length + 1) {
        int c = s[length - 2] - 'a';
        parity[c] = parity[c] ^ 1;
        if (parity[c]) {
            odd = odd + 1;
        } else {
            odd = odd - 1;
        }
        /*@ Inv Assert exists zz ss p a,
          s == s@pre && n == n@pre && z == z@pre && suffix_odd == suffix_odd@pre &&
          1 <= n && n <= LIMIT && 2 <= length && length < n &&
          Zlength(l) == n && Zlength(zz) == n && Zlength(ss) == n+1 && Zlength(p) == 26 && Zlength(a) == 27 &&
          0 <= c && c < 26 && c == l[length-2]-97 &&
          0 <= odd && odd <= 26 && odd == OddCharacters(sublist(0,length-1,l)) && odd <= k && k <= 27 &&
          0 <= answer && answer <= n*n*n && answer == CompletedDecompositions(l,length,0) &&
          (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
          ZPrefixTable(l,zz,n) &&
          SuffixOddTable(l,ss,0) &&
          CharacterParities(sublist(0,length-1,l),p) &&
          PrefixChoiceCounts(l,a,length,k) &&
          CharArray::full(s,n,l) * IntArray::full(z,n,zz) *
          IntArray::full(suffix_odd,n+1,ss) *
          IntArray::full(parity,26,p) * IntArray::full(at_most,27,a)
        */
        for (int k = odd; k <= 26; k = k + 1) {
            at_most[k] = at_most[k] + 1;
        }
        /*@ Inv Assert exists zz ss p a,
          s == s@pre && n == n@pre && z == z@pre && suffix_odd == suffix_odd@pre &&
          1 <= n && n <= LIMIT && 2 <= length && length < n &&
          Zlength(l) == n && Zlength(zz) == n && Zlength(ss) == n+1 && Zlength(p) == 26 && Zlength(a) == 27 &&
          0 <= c && c < 26 && c == l[length-2]-97 &&
          0 <= odd && odd <= 26 && odd == OddCharacters(sublist(0,length-1,l)) &&
          length <= repeat_end && repeat_end < n && RepeatedPrefix(l,length,repeat_end) &&
          0 <= ss[repeat_end] && ss[repeat_end] <= 26 &&
          0 <= answer && answer <= n*n*n && answer == CompletedDecompositions(l,length,repeat_end) &&
          (forall (t : Z), (0 <= t && t < n) => (97 <= l[t] && l[t] <= 122)) &&
          ZPrefixTable(l,zz,n) &&
          SuffixOddTable(l,ss,0) &&
          CharacterParities(sublist(0,length-1,l),p) &&
          PrefixChoiceCounts(l,a,length,27) &&
          CharArray::full(s,n,l) * IntArray::full(z,n,zz) *
          IntArray::full(suffix_odd,n+1,ss) *
          IntArray::full(parity,26,p) * IntArray::full(at_most,27,a)
        */
        for (int repeat_end = length; repeat_end < n; repeat_end = repeat_end + length) {
            answer = answer + at_most[suffix_odd[repeat_end]];
            if (repeat_end + length >= n || z[repeat_end] < length) {
                break;
            }
        }
    }
    return answer;
}
