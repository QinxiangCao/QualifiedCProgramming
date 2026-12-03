import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_lib
namespace CF09P093
open AUXLib
noncomputable section

theorem mod_bounds (x m:Int) (hm:0<m) : 0≤x%m ∧ x%m<m :=
  ⟨Int.emod_nonneg x (by omega),Int.emod_lt_of_pos x hm⟩
theorem zeros_length (n:Int) (hn:0≤n) : Zlength (Zeros n)=n := by
  simp only [Zeros,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hn]
theorem zeros_bounds (n m:Int) (hm:0<m) : Forall (fun x => 0≤x ∧ x<m) (Zeros n) := by
  unfold Zeros
  induction n.toNat with
  | zero => exact Forall.nil
  | succ n ih => exact Forall.cons ⟨le_refl _,hm⟩ ih

theorem forall_replace_nth {A:Type} {P:A → Prop} {l:List A} (hl:Forall P l) (n:Nat) {a:A} (ha:P a) :
    Forall P (replace_nth n l a) := by
  induction hl generalizing n with
  | nil => cases n <;> exact Forall.nil
  | cons hx hxs ih =>
    cases n with
    | zero => exact Forall.cons ha hxs
    | succ n => exact Forall.cons hx (ih n)
theorem forall_replace_Znth {A:Type} {P:A → Prop} {l:List A} (hl:Forall P l) (n:Int) {a:A} (ha:P a) :
    Forall P (replace_Znth n a l) := forall_replace_nth hl n.toNat ha

theorem brow_bounds (a q:List Int) (i j m:Int) (hm:0<m) : 0≤BrowEntry a q i j m ∧ BrowEntry a q i j m<m :=
  mod_bounds _ m hm
theorem row_value_bounds (a q:List Int) (i m:Int) (hm:0<m) : 0≤ARowVal a q i m ∧ ARowVal a q i m<m :=
  mod_bounds _ m hm
theorem run_bounds (a q:List Int) (i m:Int) (n:Nat) (hm:0<m) :
    0≤RunNat a q i m n ∧ RunNat a q i m n<m := by
  cases n with
  | zero => exact ⟨le_refl _,hm⟩
  | succ n => exact mod_bounds _ m hm
theorem blocked_bounds (a q:List Int) (i m:Int) (n:Nat) (hm:0<m) :
    0≤BlockedNat a q i m n ∧ BlockedNat a q i m n<m := by
  cases n with
  | zero => exact ⟨le_refl _,hm⟩
  | succ n => exact mod_bounds _ m hm

theorem q_after_properties {q:List Int} (a:List Int) (i m n:Int) (steps:Nat)
    (hq:Forall (fun x => 0≤x ∧ x<m) q) (hm:0<m) :
    Zlength (QAfterNat q a i m n steps)=Zlength q ∧
      Forall (fun x => 0≤x ∧ x<m) (QAfterNat q a i m n steps) := by
  induction steps with
  | zero => exact ⟨rfl,hq⟩
  | succ steps ih =>
    simp only [QAfterNat]
    split_ifs
    · exact ⟨(Zlength_replace_Znth _ _ _).trans ih.1,forall_replace_Znth ih.2 _ (mod_bounds _ m hm)⟩
    · exact ih

theorem dp_properties (m n:Int) (steps:Nat) (hm:0<m) (hn:0≤n) :
    Zlength (DPNat m n steps).1=n+2 ∧ Zlength (DPNat m n steps).2=2*n+4 ∧
      Forall (fun x => 0≤x ∧ x<m) (DPNat m n steps).1 ∧
      Forall (fun x => 0≤x ∧ x<m) (DPNat m n steps).2 := by
  induction steps with
  | zero => exact ⟨zeros_length _ (by omega),zeros_length _ (by omega),zeros_bounds _ _ hm,zeros_bounds _ _ hm⟩
  | succ steps ih =>
    have hq:=q_after_properties (DPNat m n steps).1 (steps+1:Int) m n (steps+1:Int).toNat ih.2.2.2 hm
    refine ⟨?_,hq.1.trans ih.2.1,?_,hq.2⟩
    · exact (Zlength_replace_Znth _ _ _).trans ih.1
    · exact forall_replace_Znth ih.2.2.1 _ (row_value_bounds _ _ _ _ hm)
end
end CF09P093
