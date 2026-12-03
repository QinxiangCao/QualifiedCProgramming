import SimpleC.SL.LeanPrinterPrelude
import AUXLib.ListLib.Arithmetic
import SumLib.ZRange
import Batteries.Data.List.Perm
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib
open AUXLib

def LuckyTriple (n : Int) (triple : (List Int×List Int)×List Int) : Prop :=
  triple.1.1.Perm (SumLib.Zrange 0 n) ∧ triple.1.2.Perm (SumLib.Zrange 0 n) ∧
  triple.2.Perm (SumLib.Zrange 0 n) ∧
  ∀ i, 0≤i ∧ i<n → Z.modulo (Znth i triple.1.1 0+Znth i triple.1.2 0) n=Znth i triple.2 0
def Pre (n : Int) : Prop := 1≤n ∧ n≤100000
def Spec (n : Int) (out : Option ((List Int×List Int)×List Int)) : Prop :=
  (∃ triple, out=some triple ∧ LuckyTriple n triple) ∨ (out=none ∧ ∀ triple, ¬LuckyTriple n triple)
def IdentityRange (len : Int) (xs : List Int) : Prop := Zlength xs=len ∧ ∀ i, 0≤i ∧ i<len → Znth i xs 0=i
def TwiceModRange (n len : Int) (xs : List Int) : Prop := Zlength xs=len ∧ ∀ i, 0≤i ∧ i<len → Znth i xs 0=Z.modulo (2*i) n

theorem identity_range_nil : IdentityRange 0 [] := ⟨rfl,by intro i hi;omega⟩
theorem twice_mod_range_nil (n : Int) : TwiceModRange n 0 [] := ⟨rfl,by intro i hi;omega⟩

theorem range_length (low : Int) (n : Nat) : Zlength (SumLib.Zrange_aux low n)=n := by
  induction n generalizing low with
  | zero => rfl
  | succ n ih => simp only [SumLib.Zrange_aux,Zlength_cons,ih,Int.natCast_add,Int.natCast_one]
theorem range_nth (n : Nat) (low i : Int) (hi : 0≤i ∧ i<n) : Znth i (SumLib.Zrange_aux low n) 0=low+i := by
  induction n generalizing low i with
  | zero => omega
  | succ n ih =>
    rw [SumLib.Zrange_aux]
    by_cases hz : i=0
    · subst i;rw [Znth0_cons,Int.add_zero]
    · rw [Znth_cons 0 i low (SumLib.Zrange_aux (low+1) n) (by omega),ih (low+1) (i-1) (by omega)]
      omega
theorem range_len (n : Int) (hn : 0≤n) : Zlength (SumLib.Zrange 0 n)=n := by
  unfold SumLib.Zrange
  rw [range_length]
  omega
theorem range_at (n i : Int) (hi : 0≤i ∧ i<n) : Znth i (SumLib.Zrange 0 n) 0=i := by
  unfold SumLib.Zrange
  rw [range_nth _ 0 i (by omega),Int.zero_add]

theorem identity_range_snoc (len : Int) (xs : List Int) (hs : IdentityRange len xs) :
    IdentityRange (len+1) (xs++[len]) := by
  have hl := hs.1
  refine ⟨?_,?_⟩
  · rw [Zlength_app,Zlength_cons,Zlength_nil,hs.1];omega
  · intro j hj
    by_cases hlt : j<len
    · have he : Znth j (xs++[len]) 0=Znth j xs 0 := ListLib.app_Znth1 0 xs [len] j (by change 0≤j ∧ j<Zlength xs;omega)
      rw [he];exact hs.2 j (by omega)
    · have he : j=len := by omega
      rw [he,app_Znth2 0 xs [len] len (by omega),hs.1,Int.sub_self]
      rfl

theorem twice_mod_range_snoc (n len : Int) (xs : List Int) (hln : 0≤len ∧ len<n) (hs : TwiceModRange n len xs) :
    TwiceModRange n (len+1) (xs++[Z.modulo (2*len) n]) := by
  have hl := hs.1
  refine ⟨?_,?_⟩
  · rw [Zlength_app,Zlength_cons,Zlength_nil,hs.1];omega
  · intro j hj
    by_cases hlt : j<len
    · have he : Znth j (xs++[Z.modulo (2*len) n]) 0=Znth j xs 0 := ListLib.app_Znth1 0 xs _ j (by change 0≤j ∧ j<Zlength xs;omega)
      rw [he];exact hs.2 j (by omega)
    · have he : j=len := by omega
      rw [he,app_Znth2 0 xs _ len (by omega),hs.1,Int.sub_self]
      rfl

theorem land_one_mod (z : Int) : Z.land z 1=z%2 := by
  have h := Z.land_ones z 1 (by omega)
  change Z.land z 1=Z.modulo z 2 at h
  rw [h]
  exact Int.fmod_eq_emod_of_nonneg _ (by omega)

theorem identity_range_eq (n : Int) (xs : List Int) (hn : 0≤n) (hs : IdentityRange n xs) : xs=SumLib.Zrange 0 n := by
  have hl := hs.1
  apply (ListLib.list_eq_ext xs (SumLib.Zrange 0 n) 0).mpr
  refine ⟨hs.1.trans (range_len n hn).symm,?_⟩
  intro i hi
  change 0≤i ∧ i<Zlength xs at hi
  change Znth i xs 0=Znth i (SumLib.Zrange 0 n) 0
  rw [range_at n i (by change 0≤i ∧ i<n;omega),hs.2 i (by omega)]

theorem double_mod_injective (n x y : Int) (hn : 0<n) (ho : n%2=1)
    (hx : 0≤x ∧ x<n) (hy : 0≤y ∧ y<n) (he : (2*x)%n=(2*y)%n) : x=y := by
  have hdx := Int.mul_ediv_add_emod (2*x) n
  have hdy := Int.mul_ediv_add_emod (2*y) n
  have hmx0 := Int.emod_nonneg (2*x) (by omega : n≠0)
  have hmxn := Int.emod_lt_of_pos (2*x) hn
  have hqx : 0≤(2*x)/n ∧ (2*x)/n≤1 := by
    refine ⟨Int.ediv_nonneg (by omega) (by omega),?_⟩
    have h := Int.ediv_lt_of_lt_mul hn (show 2*x<2*n from by omega)
    omega
  have hqy : 0≤(2*y)/n ∧ (2*y)/n≤1 := by
    refine ⟨Int.ediv_nonneg (by omega) (by omega),?_⟩
    have h := Int.ediv_lt_of_lt_mul hn (show 2*y<2*n from by omega)
    omega
  have heq : n*((2*x)/n-(2*y)/n)=2*x-2*y := by nlinarith
  have hc : (2*x)/n-(2*y)/n = -1 ∨ (2*x)/n-(2*y)/n=0 ∨ (2*x)/n-(2*y)/n=1 := by omega
  rcases hc with hc | hc | hc
  · rw [hc] at heq;omega
  · rw [hc] at heq;omega
  · rw [hc] at heq;omega

private theorem nodup_map_on {A B : Type} (f : A → B) (xs : List A) (hn : xs.Nodup)
    (hi : ∀ x y, x∈xs → y∈xs → f x=f y → x=y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hxy := hi x y List.mem_cons_self (List.mem_cons_of_mem _ hy) he.symm
      exact hnot (hxy.symm ▸ hy)
    · exact ih hnd (fun u v hu hv he => hi u v (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv) he)

theorem twice_mod_permutation (n : Int) (xs : List Int) (hn : 0<n) (ho : n%2=1) (hs : TwiceModRange n n xs) :
    xs.Perm (SumLib.Zrange 0 n) := by
  have hl := hs.1
  let f := fun i : Int => Z.modulo (2*i) n
  have he : xs=(SumLib.Zrange 0 n).map f := by
    apply (ListLib.list_eq_ext xs ((SumLib.Zrange 0 n).map f) 0).mpr
    refine ⟨?_,?_⟩
    · change Zlength xs=Zlength ((SumLib.Zrange 0 n).map f)
      have hm : Zlength ((SumLib.Zrange 0 n).map f)=Zlength (SumLib.Zrange 0 n) := ListLib.Zlength_map f _
      rw [hm,hs.1,range_len n (by omega)]
    · intro i hi
      change 0≤i ∧ i<Zlength xs at hi
      change Znth i xs 0=Znth i ((SumLib.Zrange 0 n).map f) 0
      have hm : Znth i ((SumLib.Zrange 0 n).map f) 0=f (Znth i (SumLib.Zrange 0 n) 0) :=
        ListLib.Znth_map f _ i 0 0 (by change 0≤i ∧ i<Zlength (SumLib.Zrange 0 n);rw [range_len n (by omega)];omega)
      rw [hm,range_at n i (by omega),hs.2 i (by omega)]
  rw [he]
  have hnd : ((SumLib.Zrange 0 n).map f).Nodup := by
    apply nodup_map_on f _ (SumLib.NoDup_Zrange 0 n)
    intro x y hx hy hxy
    have hx' := (SumLib.In_Zrange 0 n x).mpr hx
    have hy' := (SumLib.In_Zrange 0 n y).mpr hy
    dsimp only [f] at hxy
    simp only [Z.modulo,Int.fmod_eq_emod_of_nonneg _ (by omega : 0≤n)] at hxy
    exact double_mod_injective n x y hn ho hx' hy' hxy
  apply (List.subperm_of_subset hnd ?_).perm_of_length_le (by rw [List.length_map])
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  apply (SumLib.In_Zrange 0 n _).mp
  dsimp only [f]
  rw [Z.modulo,Int.fmod_eq_emod_of_nonneg _ (by omega)]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hn⟩

theorem sum_permutation (xs ys : List Int) (hp : xs.Perm ys) : sum xs=sum ys := by
  induction hp with
  | nil => rfl
  | cons a hp ih => simpa only [sum,List.foldr_cons] using congrArg (fun z : Int => a+z) ih
  | swap a b xs => simp only [sum,List.foldr_cons];omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem twice_sum_range_aux (low : Int) (m : Nat) :
    2*sum (SumLib.Zrange_aux low m)=(m:Int)*(2*low+(m:Int)-1) := by
  induction m generalizing low with
  | zero => simp only [SumLib.Zrange_aux,sum,List.foldr_nil,Int.natCast_zero,Int.mul_zero,Int.zero_mul]
  | succ m ih =>
    have h := ih (low+1)
    change 2*(low+sum (SumLib.Zrange_aux (low+1) m))=((m+1:Nat):Int)*(2*low+((m+1:Nat):Int)-1)
    push_cast
    nlinarith

theorem twice_sum_range (n : Int) (hn : 0≤n) : 2*sum (SumLib.Zrange 0 n)=n*(n-1) := by
  unfold SumLib.Zrange
  rw [twice_sum_range_aux]
  have he : ((n-0).toNat:Int)=n := by omega
  rw [he];ring

theorem pointwise_mod_sum (n : Int) (a b c : List Int) (hn : n≠0)
    (hab : Zlength a=Zlength b) (hac : Zlength a=Zlength c)
    (hp : ∀ i, 0≤i ∧ i<Zlength a → (Znth i a 0+Znth i b 0)%n=Znth i c 0) :
    (sum a+sum b)%n=sum c%n := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | cons y ys => have hy := Zlength_nonneg ys;rw [Zlength_nil,Zlength_cons] at hab;omega
    | nil =>
      cases c with
      | cons z zs => have hz := Zlength_nonneg zs;rw [Zlength_nil,Zlength_cons] at hac;omega
      | nil => rfl
  | cons x xs ih =>
    have hx := Zlength_nonneg xs
    cases b with
    | nil => rw [Zlength_cons,Zlength_nil] at hab;omega
    | cons y ys =>
      cases c with
      | nil => rw [Zlength_cons,Zlength_nil] at hac;omega
      | cons z zs =>
        rw [Zlength_cons,Zlength_cons] at hab hac
        have hh : (x+y)%n=z := by
          have h := hp 0 (by rw [Zlength_cons];omega)
          exact h
        have ht := ih ys zs (by omega) (by omega) (by
          intro i hi
          have h := hp (i+1) (by rw [Zlength_cons];omega)
          rw [Znth_cons 0 (i+1) x xs (by omega),Znth_cons 0 (i+1) y ys (by omega),Znth_cons 0 (i+1) z zs (by omega),show i+1-1=i by omega] at h
          exact h)
        change (x+sum xs+(y+sum ys))%n=(z+sum zs)%n
        rw [show x+sum xs+(y+sum ys)=(x+y)+(sum xs+sum ys) by ring]
        calc
          _ = (((x+y)%n)+((sum xs+sum ys)%n))%n := Int.add_emod _ _ _
          _ = (z+sum zs%n)%n := by rw [hh,ht]
          _ = (z+sum zs)%n := Int.add_emod_emod _ _ _

theorem lucky_triple_odd (n : Int) (triple : (List Int×List Int)×List Int)
    (hn : 0<n) (hl : LuckyTriple n triple) : n%2=1 := by
  rcases triple with ⟨⟨a,b⟩,c⟩
  obtain ⟨hpa,hpb,hpc,hpoint⟩ := hl
  have ha : Zlength a=n := by
    have he : Zlength a=Zlength (SumLib.Zrange 0 n) := congrArg Int.ofNat hpa.length_eq
    exact he.trans (range_len n (by omega))
  have hb : Zlength b=n := by
    have he : Zlength b=Zlength (SumLib.Zrange 0 n) := congrArg Int.ofNat hpb.length_eq
    exact he.trans (range_len n (by omega))
  have hc : Zlength c=n := by
    have he : Zlength c=Zlength (SumLib.Zrange 0 n) := congrArg Int.ofNat hpc.length_eq
    exact he.trans (range_len n (by omega))
  have hsum := pointwise_mod_sum n a b c (by omega) (by omega) (by omega) (by
    intro i hi
    have h := hpoint i (by omega)
    change Z.modulo (Znth i a 0+Znth i b 0) n=Znth i c 0 at h
    simpa only [Z.modulo,Int.fmod_eq_emod_of_nonneg _ (by omega : 0≤n)] using h)
  rw [sum_permutation a _ hpa,sum_permutation b _ hpb,sum_permutation c _ hpc] at hsum
  have htw := twice_sum_range n (by omega)
  by_contra hno
  have heven : n%2=0 := by omega
  let k := n/2
  have hnk : n=2*k := by dsimp only [k];omega
  have hk : 0<k ∧ k<n := by omega
  have hs : sum (SumLib.Zrange 0 n)=n*(k-1)+k := by nlinarith
  have hsm : sum (SumLib.Zrange 0 n)%n=k := by
    rw [hs,Int.mul_add_emod_self_left,Int.emod_eq_of_lt hk.1.le hk.2]
  have htm : (2*sum (SumLib.Zrange 0 n))%n=0 := by rw [htw,Int.mul_emod_right]
  rw [show sum (SumLib.Zrange 0 n)+sum (SumLib.Zrange 0 n)=2*sum (SumLib.Zrange 0 n) by ring,htm,hsm] at hsum
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P034_303A_lucky_permutation_triple_lib
