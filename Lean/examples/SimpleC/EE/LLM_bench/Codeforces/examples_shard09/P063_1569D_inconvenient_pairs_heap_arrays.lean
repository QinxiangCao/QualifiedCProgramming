import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

def Swap (l:List Int) (i j:Int) : List Int := replace_Znth j (Znth i l 0) (replace_Znth i (Znth j l 0) l)

theorem swap_length (l:List Int) (i j:Int) : Zlength (Swap l i j)=Zlength l := by
  unfold Swap
  rw [Zlength_replace_Znth,Zlength_replace_Znth]

theorem swap_nth (l:List Int) {i j q:Int} (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l)
    (hq:0≤q ∧ q<Zlength l) (hne:i≠j) :
    Znth q (Swap l i j) 0=if q=j then Znth i l 0 else if q=i then Znth j l 0 else Znth q l 0 := by
  unfold Swap
  by_cases he:q=j
  · subst q
    rw [if_pos rfl,Znth_replace_Znth_Same _ _ _ _ (by rw [Zlength_replace_Znth]; exact hj)]
  · rw [if_neg he,Znth_replace_Znth_Diff _ _ _ _ _ (by rw [Zlength_replace_Znth]; exact hj)
      (by rw [Zlength_replace_Znth]; exact hq) (Ne.symm he)]
    by_cases he':q=i
    · subst q
      rw [if_pos rfl,Znth_replace_Znth_Same _ _ _ _ hi]
    · rw [if_neg he',Znth_replace_Znth_Diff _ _ _ _ _ hi hq (Ne.symm he')]

theorem zip_nth {g k:List Int} {i:Int} (hlen:Zlength g=Zlength k) (hi:0≤i ∧ i<Zlength g) :
    Znth i (g.zip k) (0,0)=(Znth i g 0,Znth i k 0) := by
  have hik:0≤i ∧ i<Zlength k:=by omega
  exact ListLib.Znth_combine i g k 0 0 hi hik

theorem replace_zip {A B:Type} (i:Int) (l1:List A) (l2:List B) (a:A) (b:B) :
    replace_Znth i (a,b) (l1.zip l2)=(replace_Znth i a l1).zip (replace_Znth i b l2) :=
  ListLib.replace_Znth_combine i l1 l2 a b

theorem zip_length {g k:List Int} (hlen:Zlength g=Zlength k) : Zlength (g.zip k)=Zlength g := by
  simp only [Zlength,List.length_zip,Int.ofNat_eq_coe] at *
  omega

theorem replace_nth_set {A:Type} (l:List A) (n:Nat) (a:A) : replace_nth n l a=l.set n a := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (List.cons x) (ih n)

theorem swap_permutation {A:Type} (l:List A) (d:A) {i j:Int}
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l) :
    (replace_Znth j (Znth i l d) (replace_Znth i (Znth j l d) l)).Perm l := by
  change 0≤i ∧ i<Int.ofNat l.length at hi
  change 0≤j ∧ j<Int.ofNat l.length at hj
  simp only [Int.ofNat_eq_coe] at hi hj
  have hin:i.toNat<l.length:=by omega
  have hjn:j.toNat<l.length:=by omega
  unfold replace_Znth
  rw [replace_nth_set,replace_nth_set]
  simp only [Znth,List.getD,List.getElem?_eq_getElem hin,List.getElem?_eq_getElem hjn,Option.getD_some]
  exact List.set_set_perm hin hjn

theorem swap_read {A:Type} (l:List A) (d:A) {i j q:Int}
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l) (hq:0≤q ∧ q<Zlength l) :
    Znth q (replace_Znth j (Znth i l d) (replace_Znth i (Znth j l d) l)) d=
      if q=j then Znth i l d else if q=i then Znth j l d else Znth q l d := by
  by_cases he:q=j
  · subst q
    rw [if_pos rfl,Znth_replace_Znth_Same _ _ _ _ (by rw [Zlength_replace_Znth]; exact hj)]
  · rw [if_neg he,Znth_replace_Znth_Diff _ _ _ _ _ (by rw [Zlength_replace_Znth]; exact hj)
      (by rw [Zlength_replace_Znth]; exact hq) (Ne.symm he)]
    by_cases he':q=i
    · subst q
      rw [if_pos rfl,Znth_replace_Znth_Same _ _ _ _ hi]
    · rw [if_neg he',Znth_replace_Znth_Diff _ _ _ _ _ hi hq (Ne.symm he')]

theorem parallel_swap {g0 k0 g k:List Int} {i j:Int}
    (hp:ParallelPermutation g0 k0 g k) (hlen:Zlength g=Zlength k)
    (hi:0≤i ∧ i<Zlength g) (hj:0≤j ∧ j<Zlength g) :
    ParallelPermutation g0 k0 (Swap g i j) (Swap k i j) := by
  have he:(Swap g i j).zip (Swap k i j)=
      replace_Znth j (Znth i (g.zip k) (0,0)) (replace_Znth i (Znth j (g.zip k) (0,0)) (g.zip k)) := by
    rw [zip_nth hlen hi,zip_nth hlen hj]
    unfold Swap
    rw [replace_zip,replace_zip]
  unfold ParallelPermutation at *
  rw [he]
  exact hp.trans (swap_permutation (g.zip k) (0,0)
    (by rw [zip_length hlen]; exact hi) (by rw [zip_length hlen]; exact hj)).symm

theorem item_le_refl (a:Int×Int) : ItemLe a a := Or.inr ⟨rfl,le_refl _⟩
theorem item_le_trans {a b c:Int×Int} (h1:ItemLe a b) (h2:ItemLe b c) : ItemLe a c := by
  unfold ItemLe at *
  rcases h1 with h1 | ⟨h1,h1'⟩ <;> rcases h2 with h2 | ⟨h2,h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega,by omega⟩

theorem item_le_total (a b:Int×Int) : ItemLe a b ∨ ItemLe b a := by
  unfold ItemLe
  omega

theorem parent_bounds {child:Int} (hc:1≤child) : 0≤(child-1)/2 ∧ (child-1)/2<child := by omega
theorem child_parent {root child:Int} (hr:0≤root) (hc:child=2*root+1 ∨ child=2*root+2) :
    (child-1)/2=root ∧ 1≤child := by omega
theorem parent_children {child:Int} (hc:1≤child) :
    child=2*((child-1)/2)+1 ∨ child=2*((child-1)/2)+2 := by omega
end
end CF09P063
