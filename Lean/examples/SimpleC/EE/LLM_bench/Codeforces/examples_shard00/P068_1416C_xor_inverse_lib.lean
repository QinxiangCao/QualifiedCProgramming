import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.MaxMin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib
open AUXLib MaxMinLib
open SimpleC.SL.CommonAssertion SimpleC.SL.SeparationLogic
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
noncomputable local instance (A : Type) : DecidableEq A := Classical.decEq A
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable instance finite_pairs (n : Int) (P : Int × Int → Prop) :
    SumLib.Finite (fun p : Int × Int => ((0 ≤ p.1 ∧ p.1 < n) ∧ (0 ≤ p.2 ∧ p.2 < n)) ∧ P p) where
  enum := ((Finset.Ico 0 n).product (Finset.Ico 0 n)).toList.filter (fun p => decide (P p))
  enum_ok := by intro p; simp only[List.mem_filter,Finset.mem_toList,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Ico,decide_eq_true_eq]
  enum_nodup := List.Nodup.filter _ (Finset.nodup_toList _)

noncomputable def Inversions (a : List Int) (x count : Int) : Prop :=
  count = SumLib.sum (fun p : Int × Int => ((0 ≤ p.1 ∧ p.1 < Zlength a) ∧ (0 ≤ p.2 ∧ p.2 < Zlength a)) ∧
    p.1 < p.2 ∧ Z.lxor (Znth p.1 a 0) x > Z.lxor (Znth p.2 a 0) x) (fun _ => 1)
def Pre (a : List Int) : Prop := (1 ≤ Zlength a ∧ Zlength a ≤ 300000) ∧ Forall (fun x => 0 ≤ x ∧ x ≤ 1000000000) a
noncomputable def Spec (a : List Int) (out : Int × Int) : Prop :=
  min_value_of_subset (fun l r : Int × Int => l.1 < r.1 ∨ (l.1 = r.1 ∧ l.2 ≤ r.2))
    (fun c : Int × Int => 0 ≤ c.2 ∧ Inversions a c.2 c.1) id out
def BitAt (value bit : Int) : Int := Z.land (Z.shiftr value bit) 1
def SameHigherBits (segment : List Int) (upper bit i j : Int) : Prop :=
  ∀ k, bit < k ∧ k ≤ upper → BitAt (Znth i segment 0) k = BitAt (Znth j segment 0) k
noncomputable def BitContribution (segment : List Int) (upper bit choice count : Int) : Prop :=
  count = SumLib.sum (fun p : Int × Int =>
    ((0 ≤ p.1 ∧ p.1 < Zlength segment) ∧ (0 ≤ p.2 ∧ p.2 < Zlength segment)) ∧
    p.1 < p.2 ∧ SameHigherBits segment upper bit p.1 p.2 ∧
      ((choice=0 ∧ BitAt (Znth p.1 segment 0) bit=1 ∧ BitAt (Znth p.2 segment 0) bit=0) ∨
       (choice=1 ∧ BitAt (Znth p.1 segment 0) bit=0 ∧ BitAt (Znth p.2 segment 0) bit=1))) (fun _ => 1)
def CostAt (costs : List (List Int)) (bit choice : Int) : Int := Znth choice (Znth bit costs []) 0
def CostBound (costs : List (List Int)) (limit : Int) : Prop :=
  0 ≤ limit ∧ Zlength costs=30 ∧ ∀ bit choice, 0 ≤ bit ∧ bit < 30 → 0 ≤ choice ∧ choice < 2 →
    0 ≤ CostAt costs bit choice ∧ CostAt costs bit choice ≤ limit
noncomputable def CostTable (input : List Int) (costs : List (List Int)) : Prop :=
  Zlength costs=30 ∧ (∀ bit, 0 ≤ bit ∧ bit < 30 → Zlength (Znth bit costs [])=2) ∧
    ∀ bit choice, 0 ≤ bit ∧ bit < 30 → 0 ≤ choice ∧ choice < 2 → BitContribution input 29 bit choice (CostAt costs bit choice)
noncomputable def SolveEffect (before after : List Int) (cost_before cost_after : List (List Int)) (l r bit : Int) : Prop :=
  Zlength after=Zlength before ∧ sublist 0 l after=sublist 0 l before ∧
  sublist r (Zlength before) after=sublist r (Zlength before) before ∧
  (sublist l r before).Perm (sublist l r after) ∧ Zlength cost_before=30 ∧ Zlength cost_after=30 ∧
  (∀ b, 0 ≤ b ∧ b < 30 → Zlength (Znth b cost_before [])=2 ∧ Zlength (Znth b cost_after [])=2) ∧
  (∀ b choice, 0 ≤ b ∧ b < 30 → 0 ≤ choice ∧ choice < 2 →
    ((0 ≤ b ∧ b ≤ bit) ∧ ∃ delta, BitContribution (sublist l r before) bit b choice delta ∧
      CostAt cost_after b choice=CostAt cost_before b choice+delta) ∨
    (¬(0 ≤ b ∧ b ≤ bit) ∧ CostAt cost_after b choice=CostAt cost_before b choice)) ∧
  ((l=0 ∧ r=Zlength before ∧ bit=29 ∧ (∀ b choice, 0 ≤ b ∧ b < 30 → 0 ≤ choice ∧ choice < 2 → CostAt cost_before b choice=0)) →
    CostTable before cost_after)
noncomputable def SolveCountPrefix (before : List Int) (entry_costs current_costs : List (List Int)) (l i bit zeros ones : Int) : Prop :=
  zeros=SumLib.sum (fun k : Int => (l ≤ k ∧ k < i) ∧ BitAt (Znth k before 0) bit=0) (fun _ => 1) ∧
  ones=SumLib.sum (fun k : Int => (l ≤ k ∧ k < i) ∧ BitAt (Znth k before 0) bit=1) (fun _ => 1) ∧
  Zlength entry_costs=30 ∧ Zlength current_costs=30 ∧
  (∀ b, 0 ≤ b ∧ b < 30 → Zlength (Znth b entry_costs [])=2 ∧ Zlength (Znth b current_costs [])=2) ∧
  ∀ b choice, 0 ≤ b ∧ b < 30 → 0 ≤ choice ∧ choice < 2 →
    (b=bit ∧ ∃ delta, BitContribution (sublist l i before) bit bit choice delta ∧
      CostAt current_costs b choice=CostAt entry_costs b choice+delta) ∨
    (b≠bit ∧ CostAt current_costs b choice=CostAt entry_costs b choice)
def BitIs (bit choice value : Int) : Bool := BitAt value bit == choice
def InitializedSlice (cells : List (Option Int)) (lo hi : Int) (values : List Int) : Prop := sublist lo hi cells=values.map some
def StablePartitionPrefix (before : List Int) (scratch : List (Option Int)) (l r bit source_done write_end phase : Int) : Prop :=
  (phase=0 ∧ InitializedSlice scratch l write_end ((sublist l source_done before).filter (BitIs bit 0))) ∨
  (phase=1 ∧ InitializedSlice scratch l write_end
    ((sublist l r before).filter (BitIs bit 0)++(sublist l source_done before).filter (BitIs bit 1)))
def PartitionCopyBack (before current partitioned : List Int) (l r copied : Int) : Prop :=
  Zlength current=Zlength before ∧ Zlength partitioned=r-l ∧ sublist 0 l current=sublist 0 l before ∧
  sublist l copied current=sublist 0 (copied-l) partitioned ∧
  sublist copied (Zlength before) current=sublist copied (Zlength before) before ∧
  (sublist l r before).Perm partitioned
def InputCopyPrefix (input : List Int) (working_cells : List (Option Int)) (copied : Int) : Prop :=
  InitializedSlice working_cells 0 copied (sublist 0 copied input)
def ZeroCostPrefix (cost_cells : List (List (Option Int))) (next_row : Int) : Prop :=
  Zlength cost_cells=30 ∧ (∀ row, 0 ≤ row ∧ row < 30 → Zlength (Znth row cost_cells [])=2) ∧
  ∀ row choice, 0 ≤ row ∧ row < next_row → 0 ≤ choice ∧ choice < 2 → Znth choice (Znth row cost_cells []) none=some 0
noncomputable abbrev CostArrayMixed := naive_C_Rules.Int64Array2.mixed_full
noncomputable def XorChoicePrefix (input : List Int) (costs : List (List Int)) (next_bit inv x : Int) : Prop :=
  CostTable input costs ∧
  inv=SumLib.sum (fun bit : Int => 0 ≤ bit ∧ bit < next_bit) (fun bit => min (CostAt costs bit 0) (CostAt costs bit 1)) ∧
  x=SumLib.sum (fun bit : Int => (0 ≤ bit ∧ bit < next_bit) ∧ CostAt costs bit 1 < CostAt costs bit 0) (fun bit => Z.pow 2 bit)

theorem sum_empty {A : Type} (P : A → Prop) [SumLib.Finite P] (f : A → Int) (h : ∀ a, ¬P a) : SumLib.sum P f=0 := by
  unfold SumLib.sum
  have he : SumLib.enum (P:=P)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha;exact h a ((SumLib.enum_ok a).mpr ha)
  rw[he];rfl

theorem bit_contribution_short (segment : List Int) (upper bit choice : Int) (hlen : Zlength segment ≤ 1) :
    BitContribution segment upper bit choice 0 := by
  unfold BitContribution
  symm
  apply sum_empty
  intro p hp
  have hb:=hp.1;have hij:=hp.2.1;omega

theorem cost_bound_monotone (costs : List (List Int)) (old_limit new_limit : Int)
    (h : CostBound costs old_limit) (hle : old_limit ≤ new_limit) : CostBound costs new_limit := by
  refine ⟨by have ho:=h.1;omega,h.2.1,?_⟩
  intro bit choice hb hc
  have hv:=h.2.2 bit choice hb hc;omega

theorem solve_count_empty (before : List Int) (costs : List (List Int)) (l bit : Int)
    (hl : Zlength costs=30) (hr : ∀ b,0 ≤ b ∧ b < 30 → Zlength (Znth b costs [])=2) :
    SolveCountPrefix before costs costs l l bit 0 0 := by
  refine ⟨?_,?_,hl,hl,fun b hb=>⟨hr b hb,hr b hb⟩,?_⟩
  · symm;apply sum_empty;intro k hk;omega
  · symm;apply sum_empty;intro k hk;omega
  · intro b choice hb hc
    by_cases he : b=bit
    · left;refine ⟨he,0,?_,by omega⟩
      apply bit_contribution_short
      simp only[sublist,List.drop_take_self,Zlength_nil];omega
    · exact Or.inr ⟨he,rfl⟩

theorem solve_effect_negative (before : List Int) (costs : List (List Int)) (l r bit : Int)
    (hbit : bit < 0) (hl : Zlength costs=30) (hr : ∀ b,0 ≤ b ∧ b < 30 → Zlength (Znth b costs [])=2) :
    SolveEffect before before costs costs l r bit := by
  refine ⟨rfl,rfl,rfl,List.Perm.refl _,hl,hl,fun b hb=>⟨hr b hb,hr b hb⟩,?_,?_⟩
  · intro b choice hb hc;right;exact ⟨by omega,rfl⟩
  · intro h;omega

theorem slice_length {A : Type} (xs : List A) (lo hi : Int) (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) :
    Zlength (sublist lo hi xs)=hi-lo := ListLib.Zlength_sublist lo hi xs hl hh

theorem map_length {A B : Type} (f : A → B) (xs : List A) : Zlength (xs.map f)=Zlength xs :=
  congrArg Int.ofNat (List.length_map (f:=f))

theorem list_ext {A : Type} (xs ys : List A) (d : A) : xs=ys ↔
    Zlength xs=Zlength ys ∧ ∀ i,0 ≤ i ∧ i < Zlength xs → Znth i xs d=Znth i ys d :=
  ListLib.list_eq_ext xs ys d

theorem nth_map {A B : Type} (f : A → B) (xs : List A) (i : Int) (d : A) (e : B) (hi : 0 ≤ i ∧ i < Zlength xs) :
    Znth i (xs.map f) e=f (Znth i xs d) := ListLib.Znth_map f xs i d e hi

theorem solve_effect_short (before : List Int) (costs : List (List Int)) (l r bit : Int)
    (hlr : 0 ≤ l ∧ l ≤ r) (hrange : r ≤ Zlength before) (hshort : r-l ≤ 1)
    (hl : Zlength costs=30) (hr : ∀ b,0 ≤ b ∧ b < 30 → Zlength (Znth b costs [])=2) :
    SolveEffect before before costs costs l r bit := by
  have hs : Zlength (sublist l r before) ≤ 1 := by rw[slice_length before l r hlr hrange];exact hshort
  refine ⟨rfl,rfl,rfl,List.Perm.refl _,hl,hl,fun b hb=>⟨hr b hb,hr b hb⟩,?_,?_⟩
  · intro b choice hb hc
    by_cases hle : b ≤ bit
    · exact Or.inl ⟨⟨hb.1,hle⟩,0,bit_contribution_short _ _ _ _ hs,by omega⟩
    · exact Or.inr ⟨by omega,rfl⟩
  · intro h
    refine ⟨hl,hr,?_⟩
    intro b choice hb hc
    rw[h.2.2.2 b choice hb hc]
    apply bit_contribution_short
    omega

theorem bit_binary (value bit : Int) : BitAt value bit=0 ∨ BitAt value bit=1 := by
  unfold BitAt
  have he:=Z.land_ones (Z.shiftr value bit) 1 (by omega)
  rw[show Z.ones 1=1 from rfl,show Z.pow 2 1=2 from rfl,Z.modulo,Int.fmod_eq_emod_of_nonneg _ (by omega : (0:Int) ≤ 2)] at he
  rw[he]
  have hb:=Int.emod_nonneg (Z.shiftr value bit) (by omega : (2:Int)≠0)
  have ht:=Int.emod_lt_of_pos (Z.shiftr value bit) (by omega : (0:Int)<2)
  omega

theorem filter_partition (xs : List Int) (bit : Int) :
    xs.Perm (xs.filter (BitIs bit 0)++xs.filter (BitIs bit 1)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rcases bit_binary x bit with h|h
    · simp only[List.filter_cons,BitIs,h,beq_self_eq_true,show ((0:Int)==1)=false from rfl,ite_true,ite_false,List.cons_append]
      exact List.Perm.cons x ih
    · simp only[List.filter_cons,BitIs,h,beq_self_eq_true,show ((1:Int)==0)=false from rfl,ite_true,ite_false]
      exact (List.Perm.cons x ih).trans (List.perm_middle.symm)

theorem filter_partition_length (xs : List Int) (bit : Int) :
    Zlength (xs.filter (BitIs bit 0)++xs.filter (BitIs bit 1))=Zlength xs := by
  exact congrArg Int.ofNat (filter_partition xs bit).length_eq.symm

theorem initialized_slice_pointwise (cells : List (Option Int)) (lo hi : Int) (values : List Int) (d : Option Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength cells) (hs : InitializedSlice cells lo hi values)
    (k : Int) (hk : lo ≤ k ∧ k < hi) : Znth k cells d=some (Znth (k-lo) values 0) := by
  have hlen := congrArg Zlength hs
  rw[slice_length cells lo hi hl hh,map_length] at hlen
  have he:=congrArg (fun xs=>Znth (k-lo) xs d) hs
  dsimp only at he
  rw[Znth_sublist d lo (k-lo) hi cells hl.1 (by omega),nth_map some values (k-lo) 0 d (by omega)] at he
  simpa only[Int.sub_add_cancel] using he

theorem slice_replace_outside {A : Type} (d : A) (xs : List A) (lo hi pos : Int) (v : A)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) (hp : 0 ≤ pos ∧ pos < Zlength xs)
    (hout : pos < lo ∨ hi ≤ pos) : sublist lo hi (replace_Znth pos v xs)=sublist lo hi xs := by
  apply (list_ext _ _ d).mpr
  have hn:=Zlength_replace_Znth xs pos v
  refine ⟨by rw[slice_length _ lo hi hl (by omega),slice_length xs lo hi hl hh],?_⟩
  intro j hj
  rw[slice_length _ lo hi hl (by omega)] at hj
  rw[Znth_sublist d lo j hi _ hl.1 hj,Znth_sublist d lo j hi xs hl.1 hj]
  exact Znth_replace_Znth_Diff d xs pos (j+lo) v hp (by omega) (by omega)

theorem slice_replace_extend {A : Type} (d : A) (xs : List A) (lo pos : Int) (v : A)
    (hl : 0 ≤ lo ∧ lo ≤ pos) (hp : pos < Zlength xs) :
    sublist lo (pos+1) (replace_Znth pos v xs)=sublist lo pos xs++[v] := by
  rw[sublist_split lo (pos+1) pos _ hl (by rw[Zlength_replace_Znth];omega)]
  rw[slice_replace_outside d xs lo pos pos v hl (by omega) (by omega) (Or.inr (le_refl _))]
  rw[sublist_single d pos _ (by rw[Zlength_replace_Znth];omega),Znth_replace_Znth_Same d xs pos v (by omega)]

theorem initialized_slice_extend (cells : List (Option Int)) (lo hi : Int) (values : List Int) (v : Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi < Zlength cells) (hs : InitializedSlice cells lo hi values) :
    InitializedSlice (replace_Znth hi (some v) cells) lo (hi+1) (values++[v]) := by
  unfold InitializedSlice at hs ⊢
  rw[slice_replace_extend none cells lo hi (some v) hl hh,hs,List.map_append,List.map_cons,List.map_nil]

theorem initialized_slice_preserve (cells : List (Option Int)) (lo hi pos : Int) (values : List Int) (v : Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength cells) (hp : 0 ≤ pos ∧ pos < Zlength cells)
    (hout : pos < lo ∨ hi ≤ pos) (hs : InitializedSlice cells lo hi values) :
    InitializedSlice (replace_Znth pos (some v) cells) lo hi values := by
  unfold InitializedSlice at hs ⊢
  rw[slice_replace_outside none cells lo hi pos (some v) hl hh hp hout];exact hs

theorem partition_copy_init (before scratch_values : List Int) (l r : Int)
    (hl : 0 ≤ l ∧ l ≤ r) (hr : r ≤ Zlength before) (hp : (sublist l r before).Perm scratch_values) :
    PartitionCopyBack before before scratch_values l r l := by
  have hn:=congrArg Int.ofNat hp.length_eq
  change Zlength (sublist l r before)=Zlength scratch_values at hn
  rw[slice_length before l r hl hr] at hn
  refine ⟨rfl,hn.symm,rfl,?_,rfl,hp⟩
  rw[Int.sub_self,Zsublist_nil before l l (le_refl _),Zsublist_nil scratch_values 0 0 (le_refl _)]

theorem cost_update_bound (costs : List (List Int)) (limit delta bit choice : Int)
    (hc : CostBound costs limit) (hb : 0 ≤ bit ∧ bit < 30) (hchoice : 0 ≤ choice ∧ choice < 2)
    (hrow : Zlength (Znth bit costs [])=2) (hd : 0 ≤ delta) :
    CostBound (replace_Znth bit (replace_Znth choice (CostAt costs bit choice+delta) (Znth bit costs [])) costs) (limit+delta) := by
  refine ⟨by have h:=hc.1;omega,by rw[Zlength_replace_Znth];exact hc.2.1,?_⟩
  intro b c hbb hcc
  by_cases he : bit=b
  · subst b
    unfold CostAt
    rw[Znth_replace_Znth_Same [] costs bit _ (by rw[hc.2.1];exact hb)]
    by_cases hec : choice=c
    · subst c
      rw[Znth_replace_Znth_Same 0 (Znth bit costs []) choice _ (by rw[hrow];exact hchoice)]
      have hh:=hc.2.2 bit choice hb hchoice
      dsimp only[CostAt] at hh ⊢
      omega
    · rw[Znth_replace_Znth_Diff 0 (Znth bit costs []) choice c _ (by rw[hrow];exact hchoice) (by rw[hrow];exact hcc) hec]
      have hh:=hc.2.2 bit c hb hcc
      change 0 ≤ Znth c (Znth bit costs []) 0 ∧ Znth c (Znth bit costs []) 0 ≤ limit at hh
      omega
  · unfold CostAt
    rw[Znth_replace_Znth_Diff [] costs bit b _ (by rw[hc.2.1];exact hb) (by rw[hc.2.1];exact hbb) he]
    have hh:=hc.2.2 b c hbb hcc
    change 0 ≤ Znth c (Znth b costs []) 0 ∧ Znth c (Znth b costs []) 0 ≤ limit at hh
    omega


theorem slice_snoc {A : Type} (d : A) (xs : List A) (lo hi : Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi < Zlength xs) :
    sublist lo (hi+1) xs=sublist lo hi xs++[Znth hi xs d] := by
  rw[sublist_split lo (hi+1) hi xs hl (by omega),sublist_single d hi xs (by omega)]

theorem stable_zero_init (before : List Int) (scratch : List (Option Int)) (l r bit : Int) :
    StablePartitionPrefix before scratch l r bit l l 0 := by
  left;refine ⟨rfl,?_⟩
  unfold InitializedSlice
  rw[Zsublist_nil scratch l l (le_refl _),Zsublist_nil before l l (le_refl _)]
  rfl

theorem stable_zero_step (before : List Int) (scratch : List (Option Int)) (l r bit i p : Int)
    (hi : 0 ≤ l ∧ l ≤ i) (hir : i < r) (hr : r ≤ Zlength before)
    (hp : l ≤ p ∧ p ≤ i) (hsc : Zlength scratch=Zlength before)
    (hs : StablePartitionPrefix before scratch l r bit i p 0) :
    (BitAt (Znth i before 0) bit=0 →
      StablePartitionPrefix before (replace_Znth p (some (Znth i before 0)) scratch) l r bit (i+1) (p+1) 0) ∧
    (BitAt (Znth i before 0) bit≠0 → StablePartitionPrefix before scratch l r bit (i+1) p 0) := by
  have hinit:=hs.resolve_right (by intro h;have hbad:=h.1;omega) |>.2
  constructor
  · intro he
    left;refine ⟨rfl,?_⟩
    rw[slice_snoc 0 before l i hi (by omega),List.filter_append,List.filter_cons,List.filter_nil]
    simp only[BitIs,he,beq_self_eq_true,ite_true]
    exact initialized_slice_extend scratch l p _ (Znth i before 0) (by omega) (by omega) hinit
  · intro he
    left;refine ⟨rfl,?_⟩
    rw[slice_snoc 0 before l i hi (by omega),List.filter_append,List.filter_cons,List.filter_nil]
    simp only[BitIs,beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,ite_false,List.append_nil]
    exact hinit

theorem stable_one_init (before : List Int) (scratch : List (Option Int)) (l r bit p : Int)
    (hs : StablePartitionPrefix before scratch l r bit r p 0) :
    StablePartitionPrefix before scratch l r bit l p 1 := by
  have hinit:=hs.resolve_right (by intro h;have hbad:=h.1;omega) |>.2
  right;refine ⟨rfl,?_⟩
  rw[Zsublist_nil before l l (le_refl _),List.filter_nil,List.append_nil]
  exact hinit

theorem stable_one_step (before : List Int) (scratch : List (Option Int)) (l r bit i p : Int)
    (hi : 0 ≤ l ∧ l ≤ i) (hir : i < r) (hr : r ≤ Zlength before)
    (hp : l ≤ p ∧ p ≤ r) (hroom : BitAt (Znth i before 0) bit=1 → p < r)
    (hsc : Zlength scratch=Zlength before)
    (hs : StablePartitionPrefix before scratch l r bit i p 1) :
    (BitAt (Znth i before 0) bit=1 →
      StablePartitionPrefix before (replace_Znth p (some (Znth i before 0)) scratch) l r bit (i+1) (p+1) 1) ∧
    (BitAt (Znth i before 0) bit≠1 → StablePartitionPrefix before scratch l r bit (i+1) p 1) := by
  have hinit:=hs.resolve_left (by intro h;have hbad:=h.1;omega) |>.2
  constructor
  · intro he
    right;refine ⟨rfl,?_⟩
    rw[slice_snoc 0 before l i hi (by omega),List.filter_append,List.filter_cons,List.filter_nil]
    simp only[BitIs,he,beq_self_eq_true,ite_true]
    rw[←List.append_assoc]
    exact initialized_slice_extend scratch l p _ (Znth i before 0) (by omega) (by have hh:=hroom he;omega) hinit
  · intro he
    right;refine ⟨rfl,?_⟩
    rw[slice_snoc 0 before l i hi (by omega),List.filter_append,List.filter_cons,List.filter_nil]
    simp only[BitIs,beq_eq_false_iff_ne.mpr he,Bool.false_eq_true,ite_false,List.append_nil]
    exact hinit

theorem partition_copy_step (before current partitioned : List Int) (l r i value : Int)
    (hi : 0 ≤ l ∧ l ≤ i) (hir : i < r) (hr : r ≤ Zlength current)
    (hv : value=Znth (i-l) partitioned 0) (hs : PartitionCopyBack before current partitioned l r i) :
    PartitionCopyBack before (replace_Znth i value current) partitioned l r (i+1) := by
  obtain ⟨hlen,hplen,hpre,hseg,hpost,hperm⟩:=hs
  refine ⟨by rw[Zlength_replace_Znth];exact hlen,hplen,?_,?_,?_,hperm⟩
  · rw[slice_replace_outside 0 current 0 l i value (by omega) (by omega) (by omega) (Or.inr hi.2)];exact hpre
  · rw[slice_replace_extend 0 current l i value hi (by omega),hseg]
    have he:i+1-l=i-l+1:=by omega
    rw[he,slice_snoc 0 partitioned 0 (i-l) (by omega) (by omega),hv]
  · rw[slice_replace_outside 0 current (i+1) (Zlength before) i value (by omega) (by omega) (by omega) (Or.inl (by omega))]
    apply (list_ext _ _ 0).mpr
    refine ⟨by rw[slice_length current (i+1) _ (by omega) (by omega),slice_length before (i+1) _ (by omega) (le_refl _) ],?_⟩
    intro j hj
    rw[slice_length current (i+1) _ (by omega) (by omega)] at hj
    rw[Znth_sublist 0 (i+1) j _ current (by omega) hj,Znth_sublist 0 (i+1) j _ before (by omega) hj]
    have he:=congrArg (fun xs=>Znth (j+1) xs 0) hpost
    dsimp only at he
    rw[Znth_sublist 0 i (j+1) _ current (by omega) (by omega),Znth_sublist 0 i (j+1) _ before (by omega) (by omega)] at he
    simpa only[Int.add_assoc,Int.add_comm 1 i] using he

theorem card_as_finset {A : Type} (P : A → Prop) [SumLib.Finite P] :
    SumLib.sum P (fun _=>1)=((SumLib.enum (P:=P)).toFinset.card:Int) := by
  classical
  rw[List.toFinset_card_of_nodup (SumLib.enum_nodup (P:=P))]
  unfold SumLib.sum
  change (SumLib.enum (P:=P)).foldr (fun _ acc=>1+acc) 0=((SumLib.enum (P:=P)).length:Int)
  generalize SumLib.enum (P:=P)=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only[List.foldr_cons,List.length_cons,Nat.cast_add,Nat.cast_one];omega

theorem card_congr {A : Type} (P Q : A → Prop) [SumLib.Finite P] [SumLib.Finite Q]
    (he : ∀ x,P x ↔ Q x) : SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) := by
  classical
  rw[card_as_finset,card_as_finset]
  congr 2
  ext x
  simp only[List.mem_toFinset,← SumLib.enum_ok,he]

theorem card_bijection {A B : Type} (P : A → Prop) (Q : B → Prop) [SumLib.Finite P] [SumLib.Finite Q]
    (f : A → B) (hf : ∀ x,P x → Q (f x))
    (hinj : ∀ x y,P x → P y → f x=f y → x=y) (hsurj : ∀ y,Q y → ∃ x,P x ∧ f x=y) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) := by
  classical
  rw[card_as_finset,card_as_finset]
  apply congrArg Int.ofNat
  apply Finset.card_bij (fun x _=>f x)
  · intro x hx
    rw[List.mem_toFinset,←SumLib.enum_ok] at hx ⊢
    exact hf x hx
  · intro x hx y hy he
    rw[List.mem_toFinset,←SumLib.enum_ok] at hx hy
    exact hinj x y hx hy he
  · intro y hy
    rw[List.mem_toFinset,←SumLib.enum_ok] at hy
    obtain ⟨x,hx,he⟩:=hsurj y hy
    exact ⟨x,by rw[List.mem_toFinset,←SumLib.enum_ok];exact hx,he⟩

theorem card_disjoint_union {A : Type} (P Q R : A → Prop) [SumLib.Finite P] [SumLib.Finite Q] [SumLib.Finite R]
    (he : ∀ x,R x ↔ P x ∨ Q x) (hd : ∀ x,¬(P x ∧ Q x)) :
    SumLib.sum R (fun _=>1)=SumLib.sum P (fun _=>1)+SumLib.sum Q (fun _=>1) := by
  classical
  have hs : (SumLib.enum (P:=R)).toFinset=(SumLib.enum (P:=P)).toFinset ∪ (SumLib.enum (P:=Q)).toFinset := by
    ext x;simp only[Finset.mem_union,List.mem_toFinset,←SumLib.enum_ok,he]
  have hj : Disjoint (SumLib.enum (P:=P)).toFinset (SumLib.enum (P:=Q)).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw[List.mem_toFinset,←SumLib.enum_ok] at hx hy
    exact hd x ⟨hx,hy⟩
  rw[card_as_finset,card_as_finset,card_as_finset,hs,Finset.card_union_of_disjoint hj,Nat.cast_add]


abbrev CurrentPairs (xs : List Int) (bit choice : Int) (p : Int × Int) : Prop :=
  ((0 ≤ p.1 ∧ p.1 < Zlength xs) ∧ (0 ≤ p.2 ∧ p.2 < Zlength xs)) ∧ p.1 < p.2 ∧
    BitAt (Znth p.1 xs 0) bit=1-choice ∧ BitAt (Znth p.2 xs 0) bit=choice

theorem current_contribution (xs : List Int) (bit choice count : Int) (hc : choice=0 ∨ choice=1) :
    BitContribution xs bit bit choice count ↔ count=SumLib.sum (CurrentPairs xs bit choice) (fun _=>1) := by
  unfold BitContribution
  have he : SumLib.sum (fun p : Int × Int =>
    ((0 ≤ p.1 ∧ p.1 < Zlength xs) ∧ (0 ≤ p.2 ∧ p.2 < Zlength xs)) ∧ p.1 < p.2 ∧ SameHigherBits xs bit bit p.1 p.2 ∧
      ((choice=0 ∧ BitAt (Znth p.1 xs 0) bit=1 ∧ BitAt (Znth p.2 xs 0) bit=0) ∨
       (choice=1 ∧ BitAt (Znth p.1 xs 0) bit=0 ∧ BitAt (Znth p.2 xs 0) bit=1))) (fun _=>1) =
      SumLib.sum (CurrentPairs xs bit choice) (fun _=>1) := by
    apply card_congr
    intro p
    constructor
    · rintro ⟨hb,hij,_,hv⟩
      refine ⟨hb,hij,?_⟩
      rcases hv with ⟨hchoice,hx,hy⟩|⟨hchoice,hx,hy⟩ <;> constructor <;> omega
    · rintro ⟨hb,hij,hx,hy⟩
      refine ⟨hb,hij,by intro k hk;omega,?_⟩
      rcases hc with hc|hc
      · left;exact ⟨hc,by omega,by omega⟩
      · right;exact ⟨hc,by omega,by omega⟩
  rw[he]

theorem nth_app_left {A : Type} (xs ys : List A) (i : Int) (d : A) (hi : 0 ≤ i ∧ i < Zlength xs) :
    Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi

theorem nth_snoc {A : Type} (xs : List A) (x d : A) : Znth (Zlength xs) (xs++[x]) d=x := by
  rw[app_Znth2 d xs [x] _ (le_refl _),Int.sub_self,Znth0_cons]

theorem current_pairs_append (xs : List Int) (bit choice v : Int) :
    SumLib.sum (CurrentPairs (xs++[v]) bit choice) (fun _=>1)=
      SumLib.sum (CurrentPairs xs bit choice) (fun _=>1)+
        (if BitAt v bit=choice then
          SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength xs) ∧ BitAt (Znth i xs 0) bit=1-choice) (fun _=>1) else 0) := by
  let Added := fun p : Int × Int =>
    ((0 ≤ p.1 ∧ p.1 < Zlength xs+1) ∧ (0 ≤ p.2 ∧ p.2 < Zlength xs+1)) ∧
    p.2=Zlength xs ∧ p.1 < Zlength xs ∧ BitAt (Znth p.1 xs 0) bit=1-choice ∧ BitAt v bit=choice
  have hn:=Zlength_nonneg xs
  have hsplit : ∀ p,CurrentPairs (xs++[v]) bit choice p ↔ CurrentPairs xs bit choice p ∨ Added p := by
    intro p
    constructor
    · rintro ⟨⟨hx,hy⟩,hij,hxb,hyb⟩
      simp only[Zlength_app,Zlength_cons,Zlength_nil] at hx hy
      have hix : 0 ≤ p.1 ∧ p.1 < Zlength xs := by omega
      rw[nth_app_left xs [v] p.1 0 hix] at hxb
      by_cases hlast : p.2=Zlength xs
      · rw[hlast,nth_snoc] at hyb
        exact Or.inr ⟨⟨hx,hy⟩,hlast,hix.2,hxb,hyb⟩
      · have hiy : 0 ≤ p.2 ∧ p.2 < Zlength xs := by omega
        rw[nth_app_left xs [v] p.2 0 hiy] at hyb
        exact Or.inl ⟨⟨hix,hiy⟩,hij,hxb,hyb⟩
    · intro h
      rcases h with ⟨⟨hx,hy⟩,hij,hxb,hyb⟩|⟨⟨hx,hy⟩,hlast,hix,hxb,hyb⟩
      · refine ⟨⟨?_,?_⟩,hij,?_,?_⟩
        · simp only[Zlength_app,Zlength_cons,Zlength_nil];omega
        · simp only[Zlength_app,Zlength_cons,Zlength_nil];omega
        · rw[nth_app_left xs [v] p.1 0 hx];exact hxb
        · rw[nth_app_left xs [v] p.2 0 hy];exact hyb
      · refine ⟨⟨?_,?_⟩,by omega,?_,?_⟩
        · simpa only[Zlength_app,Zlength_cons,Zlength_nil] using hx
        · simpa only[Zlength_app,Zlength_cons,Zlength_nil] using hy
        · rw[nth_app_left xs [v] p.1 0 ⟨hx.1,hix⟩];exact hxb
        · rw[hlast,nth_snoc];exact hyb
  have hd : ∀ p,¬(CurrentPairs xs bit choice p ∧ Added p) := by
    intro p ⟨h,hadd⟩
    have hj:=h.1.2.2;have he:=hadd.2.1;omega
  rw[card_disjoint_union (CurrentPairs xs bit choice) Added (CurrentPairs (xs++[v]) bit choice) hsplit hd]
  congr 1
  by_cases hv : BitAt v bit=choice
  · rw[if_pos hv]
    apply card_bijection Added (fun i : Int => (0 ≤ i ∧ i < Zlength xs) ∧ BitAt (Znth i xs 0) bit=1-choice) Prod.fst
    · intro p hp;exact ⟨⟨hp.1.1.1,hp.2.2.1⟩,hp.2.2.2.1⟩
    · intro p q hp hq he
      apply Prod.ext he
      exact hp.2.1.trans hq.2.1.symm
    · intro i hi
      refine ⟨(i,Zlength xs),?_,rfl⟩
      exact ⟨⟨by dsimp only[Prod.fst];omega,by dsimp only[Prod.snd];omega⟩,rfl,hi.1.2,hi.2,hv⟩
  · rw[if_neg hv]
    apply sum_empty
    intro p hp;exact hv hp.2.2.2.2

theorem contribution_append (xs : List Int) (bit choice count v : Int) (hc : choice=0 ∨ choice=1)
    (hp : BitContribution xs bit bit choice count) :
    BitContribution (xs++[v]) bit bit choice
      (count+(if BitAt v bit=choice then
        SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength xs) ∧ BitAt (Znth i xs 0) bit=1-choice) (fun _=>1) else 0)) := by
  rw[current_contribution _ _ _ _ hc] at hp ⊢
  rw[current_pairs_append,hp]


theorem count_as_sum (lo hi : Int) (P : Int → Prop) :
    SumLib.sum (fun i : Int => (lo ≤ i ∧ i < hi) ∧ P i) (fun _=>1)=
      SumLib.sum (fun i : Int => lo ≤ i ∧ i < hi) (fun i=>if P i then 1 else 0) := by
  classical
  simp only[SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only[List.filter_cons,h,decide_true,ite_true,List.foldr_cons,ih]
    · simp only[List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,List.foldr_cons,ih,Int.zero_add]

theorem count_extend (lo hi : Int) (P : Int → Prop) (hh : lo ≤ hi) :
    SumLib.sum (fun i : Int => (lo ≤ i ∧ i < hi+1) ∧ P i) (fun _=>1)=
      SumLib.sum (fun i : Int => (lo ≤ i ∧ i < hi) ∧ P i) (fun _=>1)+(if P hi then 1 else 0) := by
  rw[count_as_sum,count_as_sum,SumLib.sum_Z_range_extend_right lo hi _ hh]

theorem slice_bit_count (xs : List Int) (lo hi bit choice : Int) (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) :
    SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength (sublist lo hi xs)) ∧ BitAt (Znth i (sublist lo hi xs) 0) bit=choice) (fun _=>1)=
    SumLib.sum (fun i : Int => (lo ≤ i ∧ i < hi) ∧ BitAt (Znth i xs 0) bit=choice) (fun _=>1) := by
  have hlen:=slice_length xs lo hi hl hh
  apply card_bijection _ _ (fun i=>i+lo)
  · intro i hi'
    refine ⟨by omega,?_⟩
    have hb:=hi'.2
    rw[Znth_sublist 0 lo i hi xs hl.1 (by omega)] at hb
    exact hb
  · intro i j hi' hj' he;omega
  · intro j hj
    refine ⟨j-lo,⟨by omega,?_⟩,by omega⟩
    rw[Znth_sublist 0 lo (j-lo) hi xs hl.1 (by omega),Int.sub_add_cancel]
    exact hj.2

theorem cost_value_update (costs : List (List Int)) (bit choice delta b c : Int)
    (hl : Zlength costs=30) (hb : 0 ≤ bit ∧ bit < 30) (hc : 0 ≤ choice ∧ choice < 2)
    (hr : Zlength (Znth bit costs [])=2) (hbb : 0 ≤ b ∧ b < 30) (hcc : 0 ≤ c ∧ c < 2) :
    CostAt (replace_Znth bit (replace_Znth choice (CostAt costs bit choice+delta) (Znth bit costs [])) costs) b c =
      CostAt costs b c+(if b=bit ∧ c=choice then delta else 0) := by
  by_cases he : b=bit
  · subst b
    unfold CostAt
    rw[Znth_replace_Znth_Same [] costs bit _ (by rw[hl];exact hb)]
    by_cases hec : c=choice
    · subst c
      rw[Znth_replace_Znth_Same 0 (Znth bit costs []) choice _ (by rw[hr];exact hc),if_pos ⟨rfl,rfl⟩]
    · rw[Znth_replace_Znth_Diff 0 (Znth bit costs []) choice c _ (by rw[hr];exact hc) (by rw[hr];exact hcc) (Ne.symm hec),if_neg (by omega),Int.add_zero]
  · unfold CostAt
    rw[Znth_replace_Znth_Diff [] costs bit b _ (by rw[hl];exact hb) (by rw[hl];exact hbb) (Ne.symm he),if_neg (by omega),Int.add_zero]

theorem solve_count_step (before : List Int) (entry current : List (List Int)) (l i bit zeros ones choice : Int)
    (hl : 0 ≤ l ∧ l ≤ i) (hi : i < Zlength before) (hb : 0 ≤ bit ∧ bit < 30)
    (hc : choice=0 ∨ choice=1) (hbit : BitAt (Znth i before 0) bit=choice)
    (hs : SolveCountPrefix before entry current l i bit zeros ones) :
    SolveCountPrefix before entry
      (replace_Znth bit (replace_Znth choice (CostAt current bit choice+(if choice=0 then ones else zeros)) (Znth bit current [])) current)
      l (i+1) bit (zeros+(if choice=0 then 1 else 0)) (ones+(if choice=1 then 1 else 0)) := by
  obtain ⟨hz,ho,hel,hcl,hrows,hcells⟩:=hs
  have hchoice : 0 ≤ choice ∧ choice < 2 := by omega
  have hrow:=hrows bit hb |>.2
  refine ⟨?_,?_,hel,by rw[Zlength_replace_Znth];exact hcl,?_,?_⟩
  · rw[count_extend l i _ hl.2,hbit,hz]
    congr 1
    by_cases h : choice=0 <;> simp only[h,ite_true,ite_false]
  · rw[count_extend l i _ hl.2,hbit,ho]
    congr 1
    by_cases h : choice=1 <;> simp only[h,ite_true,ite_false]
  · intro b hbb
    refine ⟨(hrows b hbb).1,?_⟩
    by_cases he : bit=b
    · subst b
      rw[Znth_replace_Znth_Same [] current bit _ (by rw[hcl];exact hb),Zlength_replace_Znth];exact hrow
    · rw[Znth_replace_Znth_Diff [] current bit b _ (by rw[hcl];exact hb) (by rw[hcl];exact hbb) he]
      exact (hrows b hbb).2
  · intro b c hbb hcc
    by_cases he : b=bit
    · subst b
      have hold:=(hcells bit c hb hcc).resolve_right (by intro h;exact h.1 rfl)
      obtain ⟨delta,hdelta,hcost⟩:=hold.2
      have hcb : c=0 ∨ c=1 := by omega
      have hnew:=contribution_append (sublist l i before) bit c delta (Znth i before 0) hcb hdelta
      rw[←slice_snoc 0 before l i hl hi,hbit,slice_bit_count before l i bit (1-c) hl (le_of_lt hi)] at hnew
      have hadd : (if choice=c then
          SumLib.sum (fun j : Int => (l ≤ j ∧ j < i) ∧ BitAt (Znth j before 0) bit=1-c) (fun _=>1) else 0)=
          if c=choice then (if choice=0 then ones else zeros) else 0 := by
        rcases hc with rfl|rfl <;> rcases hcb with rfl|rfl <;>
          simp only[Int.sub_zero,Int.sub_self,eq_self_iff_true,show (0:Int)≠1 by omega,show (1:Int)≠0 by omega,ite_false,ite_true]
        · rw[ho];apply card_congr;intro j;rfl
        · rw[hz];apply card_congr;intro j;rfl
      rw[hadd] at hnew
      left;refine ⟨rfl,_,hnew,?_⟩
      rw[cost_value_update current bit choice _ bit c hcl hb hchoice hrow hb hcc,hcost]
      simp only[eq_self_iff_true,true_and]
      omega
    · right;refine ⟨he,?_⟩
      have hold:=(hcells b c hbb hcc).resolve_left (by intro h;exact he h.1)
      rw[cost_value_update current bit choice _ b c hcl hb hchoice hrow hbb hcc,if_neg (by omega),Int.add_zero]
      exact hold.2


def selectedIndices (P : Int → Bool) : List Int → List Int
  | [] => []
  | x::xs => if P x then 0::(selectedIndices P xs).map (fun i=>i+1) else (selectedIndices P xs).map (fun i=>i+1)

theorem selected_member (P : Int → Bool) (xs : List Int) (i : Int) (hi : i ∈ selectedIndices P xs) :
    (0 ≤ i ∧ i < Zlength xs) ∧ P (Znth i xs 0)=true := by
  induction xs generalizing i with
  | nil => simp only[selectedIndices,List.not_mem_nil] at hi
  | cons x xs ih =>
    have hl:Zlength (x::xs)=Zlength xs+1:=Zlength_cons x xs
    by_cases hx : P x=true
    · rw[selectedIndices,if_pos hx] at hi
      rcases List.mem_cons.mp hi with he|hin
      · subst i;rw[Znth0_cons];exact ⟨by have hn:=Zlength_nonneg xs;omega,hx⟩
      · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hin
        have hb:=ih j hj
        refine ⟨by omega,?_⟩
        rw[Znth_cons 0 (j+1) x xs (by omega),Int.add_sub_cancel];exact hb.2
    · rw[selectedIndices,if_neg hx] at hi
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hi
      have hb:=ih j hj
      refine ⟨by omega,?_⟩
      rw[Znth_cons 0 (j+1) x xs (by omega),Int.add_sub_cancel];exact hb.2

theorem selected_complete (P : Int → Bool) (xs : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength xs)
    (hp : P (Znth i xs 0)=true) : i ∈ selectedIndices P xs := by
  induction xs generalizing i with
  | nil => change 0 ≤ i ∧ i < 0 at hi;omega
  | cons x xs ih =>
    have hl:Zlength (x::xs)=Zlength xs+1:=Zlength_cons x xs
    by_cases hzero : i=0
    · subst i
      rw[Znth0_cons] at hp
      rw[selectedIndices,if_pos hp]
      exact List.mem_cons_self
    · have hb:0 ≤ i-1 ∧ i-1 < Zlength xs:=by omega
      rw[Znth_cons 0 i x xs (by omega)] at hp
      have hm: i ∈ (selectedIndices P xs).map (fun j=>j+1) :=
        List.mem_map.mpr ⟨i-1,ih (i-1) hb hp,by omega⟩
      by_cases hx : P x=true
      · rw[selectedIndices,if_pos hx];exact List.mem_cons_of_mem _ hm
      · rw[selectedIndices,if_neg hx];exact hm

theorem selected_order (P : Int → Bool) (xs : List Int) : (selectedIndices P xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hmap : ((selectedIndices P xs).map (fun i=>i+1)).Pairwise (· < ·) := by
      rw[List.pairwise_map]
      exact ih.imp (by intro i j hij;change i+1 < j+1;omega)
    by_cases hx : P x=true
    · rw[selectedIndices,if_pos hx,List.pairwise_cons]
      refine ⟨?_,hmap⟩
      intro i hi
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hi
      have hb:=(selected_member P xs j hj).1;omega
    · rw[selectedIndices,if_neg hx];exact hmap

theorem selected_values (P : Int → Bool) (xs : List Int) :
    (selectedIndices P xs).map (fun i=>Znth i xs 0)=xs.filter P := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hmap : ((selectedIndices P xs).map (fun i=>i+1)).map (fun i=>Znth i (x::xs) 0)=
        (selectedIndices P xs).map (fun i=>Znth i xs 0) := by
      rw[List.map_map]
      apply List.map_congr_left
      intro i hi
      have hb:=(selected_member P xs i hi).1
      dsimp only[Function.comp_apply]
      rw[Znth_cons 0 (i+1) x xs (by omega),Int.add_sub_cancel]
    by_cases hx : P x=true
    · rw[selectedIndices,if_pos hx,List.map_cons,Znth0_cons,hmap,ih,List.filter_cons,if_pos hx]
    · rw[selectedIndices,if_neg hx,hmap,ih,List.filter_cons,if_neg hx]

theorem selected_length (P : Int → Bool) (xs : List Int) : Zlength (selectedIndices P xs)=Zlength (xs.filter P) := by
  have hh:=congrArg Zlength (selected_values P xs)
  rw[map_length] at hh;exact hh

theorem member_nth (xs : List Int) (x : Int) (hx : x ∈ xs) : ∃ i:Int,0 ≤ i ∧ i < Zlength xs ∧ Znth i xs 0=x := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,?_,?_⟩
  · change (i:Int) < (xs.length:Int);omega
  · change xs.getD i 0=x
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact he

theorem nth_mem (xs : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength xs) : Znth i xs 0 ∈ xs :=
  SumLib.Znth_In_Zlength xs 0 i hi

theorem selected_rank (P : Int → Bool) (xs : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength (xs.filter P)) :
    (0 ≤ Znth i (selectedIndices P xs) 0 ∧ Znth i (selectedIndices P xs) 0 < Zlength xs) ∧
    P (Znth i (xs.filter P) 0)=true ∧
    Znth (Znth i (selectedIndices P xs) 0) xs 0=Znth i (xs.filter P) 0 := by
  have hib : 0 ≤ i ∧ i < Zlength (selectedIndices P xs) := by rw[selected_length];exact hi
  have hm:=selected_member P xs _ (nth_mem _ i hib)
  have hv:=congrArg (fun vals=>Znth i vals 0) (selected_values P xs)
  dsimp only at hv
  rw[nth_map _ _ i 0 0 hib] at hv
  exact ⟨hm.1,hv ▸ hm.2,hv⟩

theorem pairwise_nth_lt (xs : List Int) (h : xs.Pairwise (· < ·)) (i j : Int)
    (hi : 0 ≤ i) (hij : i < j) (hj : j < Zlength xs) : Znth i xs 0 < Znth j xs 0 := by
  have hin : i.toNat < xs.length := by change j < (xs.length:Int) at hj;omega
  have hjn : j.toNat < xs.length := by change j < (xs.length:Int) at hj;omega
  have hp:=List.pairwise_iff_getElem.mp h i.toNat j.toNat hin hjn (by omega)
  change xs.getD i.toNat 0 < xs.getD j.toNat 0
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hin,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hjn]
  exact hp

theorem selected_rank_order (P : Int → Bool) (xs : List Int) (i j : Int)
    (hi : 0 ≤ i ∧ i < Zlength (xs.filter P)) (hj : 0 ≤ j ∧ j < Zlength (xs.filter P)) :
    (Znth i (selectedIndices P xs) 0 < Znth j (selectedIndices P xs) 0 ↔ i < j) := by
  have hl:=selected_length P xs
  constructor
  · intro hlt
    by_contra hn
    by_cases he:i=j
    · subst j;omega
    · have hr:=pairwise_nth_lt (selectedIndices P xs) (selected_order P xs) j i hj.1 (by omega) (by omega)
      omega
  · intro hlt;exact pairwise_nth_lt (selectedIndices P xs) (selected_order P xs) i j hi.1 hlt (by omega)


abbrev ContributionBody (xs : List Int) (upper bit choice : Int) (p : Int × Int) : Prop :=
  p.1 < p.2 ∧ SameHigherBits xs upper bit p.1 p.2 ∧
    ((choice=0 ∧ BitAt (Znth p.1 xs 0) bit=1 ∧ BitAt (Znth p.2 xs 0) bit=0) ∨
     (choice=1 ∧ BitAt (Znth p.1 xs 0) bit=0 ∧ BitAt (Znth p.2 xs 0) bit=1))

abbrev ContributionPairs (xs : List Int) (upper bit choice : Int) (p : Int × Int) : Prop :=
  ((0 ≤ p.1 ∧ p.1 < Zlength xs) ∧ (0 ≤ p.2 ∧ p.2 < Zlength xs)) ∧ ContributionBody xs upper bit choice p

abbrev SelectedContributionPairs (xs : List Int) (upper bit choice flag : Int) (p : Int × Int) : Prop :=
  ((0 ≤ p.1 ∧ p.1 < Zlength xs) ∧ (0 ≤ p.2 ∧ p.2 < Zlength xs)) ∧
    ContributionBody xs upper bit choice p ∧ BitAt (Znth p.1 xs 0) upper=flag ∧ BitAt (Znth p.2 xs 0) upper=flag

theorem selected_rank_injective (P : Int → Bool) (xs : List Int) (i j : Int)
    (hi : 0 ≤ i ∧ i < Zlength (xs.filter P)) (hj : 0 ≤ j ∧ j < Zlength (xs.filter P))
    (he : Znth i (selectedIndices P xs) 0=Znth j (selectedIndices P xs) 0) : i=j := by
  have h1:=selected_rank_order P xs i j hi hj
  have h2:=selected_rank_order P xs j i hj hi
  omega

theorem filtered_contribution_body (xs : List Int) (upper bit choice flag i j : Int)
    (hb : bit < upper)
    (hi : 0 ≤ i ∧ i < Zlength (xs.filter (BitIs upper flag)))
    (hj : 0 ≤ j ∧ j < Zlength (xs.filter (BitIs upper flag))) :
    ContributionBody (xs.filter (BitIs upper flag)) (upper-1) bit choice (i,j) ↔
      ContributionBody xs upper bit choice
        (Znth i (selectedIndices (BitIs upper flag) xs) 0,Znth j (selectedIndices (BitIs upper flag) xs) 0) := by
  obtain ⟨hix,hip,hiv⟩:=selected_rank (BitIs upper flag) xs i hi
  obtain ⟨hjx,hjp,hjv⟩:=selected_rank (BitIs upper flag) xs j hj
  have hiupper : BitAt (Znth i (xs.filter (BitIs upper flag)) 0) upper=flag := beq_iff_eq.mp hip
  have hjupper : BitAt (Znth j (xs.filter (BitIs upper flag)) 0) upper=flag := beq_iff_eq.mp hjp
  have hord:=selected_rank_order (BitIs upper flag) xs i j hi hj
  constructor
  · rintro ⟨hij,higher,hbits⟩
    refine ⟨hord.mpr hij,?_,?_⟩
    · intro k hk
      rw[hiv,hjv]
      by_cases he : k=upper
      · rw[he,hiupper,hjupper]
      · exact higher k (by omega)
    · simpa only[Prod.fst,Prod.snd,hiv,hjv] using hbits
  · rintro ⟨hij,higher,hbits⟩
    refine ⟨hord.mp hij,?_,?_⟩
    · intro k hk
      have hh:=higher k (by omega)
      simpa only[hiv,hjv] using hh
    · simpa only[Prod.fst,Prod.snd,hiv,hjv] using hbits

theorem contribution_filter_count (xs : List Int) (upper bit choice flag : Int) (hb : bit < upper) :
    SumLib.sum (ContributionPairs (xs.filter (BitIs upper flag)) (upper-1) bit choice) (fun _=>1)=
      SumLib.sum (SelectedContributionPairs xs upper bit choice flag) (fun _=>1) := by
  apply card_bijection _ _ (fun p : Int × Int =>
    (Znth p.1 (selectedIndices (BitIs upper flag) xs) 0,Znth p.2 (selectedIndices (BitIs upper flag) xs) 0))
  · intro p hp
    have hi:=selected_rank (BitIs upper flag) xs p.1 hp.1.1
    have hj:=selected_rank (BitIs upper flag) xs p.2 hp.1.2
    refine ⟨⟨hi.1,hj.1⟩,(filtered_contribution_body xs upper bit choice flag p.1 p.2 hb hp.1.1 hp.1.2).mp hp.2,?_,?_⟩
    · rw[hi.2.2];exact beq_iff_eq.mp hi.2.1
    · rw[hj.2.2];exact beq_iff_eq.mp hj.2.1
  · intro p q hp hq he
    have he1:=congrArg Prod.fst he
    have he2:=congrArg Prod.snd he
    exact Prod.ext
      (selected_rank_injective (BitIs upper flag) xs p.1 q.1 hp.1.1 hq.1.1 he1)
      (selected_rank_injective (BitIs upper flag) xs p.2 q.2 hp.1.2 hq.1.2 he2)
  · intro p hp
    have him:=selected_complete (BitIs upper flag) xs p.1 hp.1.1 (beq_iff_eq.mpr hp.2.2.1)
    have hjm:=selected_complete (BitIs upper flag) xs p.2 hp.1.2 (beq_iff_eq.mpr hp.2.2.2)
    obtain ⟨i,hi0,hi1,hiv⟩:=member_nth _ p.1 him
    obtain ⟨j,hj0,hj1,hjv⟩:=member_nth _ p.2 hjm
    rw[selected_length] at hi1 hj1
    refine ⟨(i,j),⟨⟨⟨hi0,hi1⟩,⟨hj0,hj1⟩⟩,?_⟩,?_⟩
    · apply (filtered_contribution_body xs upper bit choice flag i j hb ⟨hi0,hi1⟩ ⟨hj0,hj1⟩).mpr
      rw[hiv,hjv];exact hp.2.1
    · exact Prod.ext hiv hjv

theorem contribution_partition_count (xs : List Int) (upper bit choice : Int) (hb : bit < upper) :
    SumLib.sum (ContributionPairs xs upper bit choice) (fun _=>1)=
      SumLib.sum (ContributionPairs (xs.filter (BitIs upper 0)) (upper-1) bit choice) (fun _=>1)+
      SumLib.sum (ContributionPairs (xs.filter (BitIs upper 1)) (upper-1) bit choice) (fun _=>1) := by
  rw[contribution_filter_count xs upper bit choice 0 hb,contribution_filter_count xs upper bit choice 1 hb]
  apply card_disjoint_union
  · intro p
    constructor
    · intro hp
      have he:=hp.2.2.1 upper ⟨hb,le_refl _⟩
      rcases bit_binary (Znth p.1 xs 0) upper with hz|ho
      · exact Or.inl ⟨hp.1,hp.2,hz,by omega⟩
      · exact Or.inr ⟨hp.1,hp.2,ho,by omega⟩
    · rintro (h|h) <;> exact ⟨h.1,h.2.1⟩
  · intro p ⟨h0,h1⟩
    have hz:=h0.2.2.1;have ho:=h1.2.2.1;omega

theorem contribution_partition (xs : List Int) (upper bit choice left right : Int) (hb : bit < upper)
    (hl : BitContribution (xs.filter (BitIs upper 0)) (upper-1) bit choice left)
    (hr : BitContribution (xs.filter (BitIs upper 1)) (upper-1) bit choice right) :
    BitContribution xs upper bit choice (left+right) := by
  change left=SumLib.sum (ContributionPairs (xs.filter (BitIs upper 0)) (upper-1) bit choice) (fun _=>1) at hl
  change right=SumLib.sum (ContributionPairs (xs.filter (BitIs upper 1)) (upper-1) bit choice) (fun _=>1) at hr
  change left+right=SumLib.sum (ContributionPairs xs upper bit choice) (fun _=>1)
  rw[contribution_partition_count xs upper bit choice hb,hl,hr]


theorem input_copy_init (input : List Int) (cells : List (Option Int)) : InputCopyPrefix input cells 0 := by
  unfold InputCopyPrefix InitializedSlice
  rw[Zsublist_nil cells 0 0 (le_refl _),Zsublist_nil input 0 0 (le_refl _)]
  rfl

theorem input_copy_step (input : List Int) (cells : List (Option Int)) (i : Int)
    (hl : Zlength cells=Zlength input) (hi : 0 ≤ i ∧ i < Zlength input)
    (hs : InputCopyPrefix input cells i) :
    InputCopyPrefix input (replace_Znth i (some (Znth i input 0)) cells) (i+1) := by
  unfold InputCopyPrefix
  rw[slice_snoc 0 input 0 i ⟨le_refl _,hi.1⟩ hi.2]
  exact initialized_slice_extend cells 0 i _ _ ⟨le_refl _,hi.1⟩ (by omega) hs

theorem input_copy_complete (input : List Int) (cells : List (Option Int))
    (hl : Zlength cells=Zlength input) (hs : InputCopyPrefix input cells (Zlength input)) : cells=input.map some := by
  unfold InputCopyPrefix InitializedSlice at hs
  rw[sublist_self input _ rfl,←hl,sublist_self cells _ rfl] at hs
  exact hs

theorem zero_cost_init (cells : List (List (Option Int))) (hl : Zlength cells=30)
    (hr : ∀ row,0 ≤ row ∧ row < 30 → Zlength (Znth row cells [])=2) : ZeroCostPrefix cells 0 := by
  exact ⟨hl,hr,by intro row choice hb hc;omega⟩

theorem zero_cost_step (cells : List (List (Option Int))) (row : Int) (hb : 0 ≤ row ∧ row < 30)
    (hs : ZeroCostPrefix cells row) : ZeroCostPrefix (replace_Znth row [some 0,some 0] cells) (row+1) := by
  obtain ⟨hl,hr,hzero⟩:=hs
  refine ⟨by rw[Zlength_replace_Znth];exact hl,?_,?_⟩
  · intro r hrr
    by_cases he:row=r
    · subst r;rw[Znth_replace_Znth_Same [] cells row _ (by rw[hl];exact hb)];rfl
    · rw[Znth_replace_Znth_Diff [] cells row r _ (by rw[hl];exact hb) (by rw[hl];exact hrr) he];exact hr r hrr
  · intro r choice hrr hc
    by_cases he:row=r
    · subst r
      rw[Znth_replace_Znth_Same [] cells row _ (by rw[hl];exact hb)]
      have hchoice:choice=0 ∨ choice=1:=by omega
      rcases hchoice with rfl|rfl <;> rfl
    · rw[Znth_replace_Znth_Diff [] cells row r _ (by rw[hl];exact hb) (by rw[hl];omega) he]
      exact hzero r choice (by omega) hc

theorem zero_cost_complete (cells : List (List (Option Int))) (hs : ZeroCostPrefix cells 30) :
    cells=(List.replicate 30 [0,0]).map (List.map some) := by
  obtain ⟨hl,hr,hzero⟩:=hs
  apply (list_ext _ _ []).mpr
  refine ⟨by rw[map_length];exact hl,?_⟩
  intro r hrr
  have hb:0 ≤ r ∧ r < 30:=by omega
  rw[nth_map _ _ r [] [] (by exact hb),Znth_repeat_lt [] 30 r [0,0] (by omega)]
  apply (list_ext _ _ none).mpr
  refine ⟨hr r hb,?_⟩
  intro choice hc
  have hchoice:choice=0 ∨ choice=1:=by have hn:=hr r hb;omega
  have hz:=hzero r choice hb (by have hn:=hr r hb;omega)
  rcases hchoice with rfl|rfl <;> exact hz

theorem zero_cost_bound : CostBound (List.replicate 30 [0,0]) 0 := by
  refine ⟨le_refl _,rfl,?_⟩
  intro bit choice hb hc
  unfold CostAt
  rw[Znth_repeat_lt [] 30 bit [0,0] (by omega)]
  have he:choice=0 ∨ choice=1:=by omega
  rcases he with rfl|rfl <;> exact ⟨le_refl _,le_refl _⟩

theorem full_range_cost_table (before after : List Int) (initial costs : List (List Int))
    (hs : SolveEffect before after initial costs 0 (Zlength before) 29)
    (hz : ∀ bit choice,0 ≤ bit ∧ bit < 30 → 0 ≤ choice ∧ choice < 2 → CostAt initial bit choice=0) :
    CostTable before costs := hs.2.2.2.2.2.2.2.2 ⟨rfl,rfl,rfl,hz⟩

theorem counting_budget (capacity bit length done added : Int)
    (hb : 0 ≤ bit) (hl : 0 ≤ done ∧ done < length) (ha : 0 ≤ added ∧ added ≤ done) :
    capacity+done*done+added ≤ capacity+(bit+1)*length*length := by
  have hs:done*done+added ≤ length*length := by nlinarith only[hl.1,hl.2,ha.2]
  have hm:=mul_nonneg hb (sq_nonneg length)
  nlinarith only[hs,hm]

theorem recursive_budget (capacity bit left right : Int) (hb : 0 ≤ bit) (hl : 0 ≤ left) (hr : 0 ≤ right) :
    capacity+(left+right)*(left+right)+bit*left*left+bit*right*right ≤
      capacity+(bit+1)*(left+right)*(left+right) := by
  have hm:=mul_nonneg hb (mul_nonneg hl hr)
  nlinarith only[hm]


theorem filter_count (P : Int → Bool) (xs : List Int) :
    SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength xs) ∧ P (Znth i xs 0)=true) (fun _=>1)=Zlength (xs.filter P) := by
  have he : SumLib.sum (fun i : Int => 0 ≤ i ∧ i < Zlength (xs.filter P)) (fun _=>1)=
      SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength xs) ∧ P (Znth i xs 0)=true) (fun _=>1) := by
    apply card_bijection _ _ (fun i=>Znth i (selectedIndices P xs) 0)
    · intro i hi
      have h:=selected_rank P xs i hi
      refine ⟨h.1,?_⟩
      rw[h.2.2];exact h.2.1
    · intro i j hi hj he;exact selected_rank_injective P xs i j hi hj he
    · intro i hi
      have hm:=selected_complete P xs i hi.1 hi.2
      obtain ⟨j,hj0,hj1,hje⟩:=member_nth _ i hm
      rw[selected_length] at hj1
      exact ⟨j,⟨hj0,hj1⟩,hje⟩
  rw[SumLib.sum_Z_range_const 0 (Zlength (xs.filter P)) 1 (Zlength_nonneg _),Int.sub_zero,Int.mul_one] at he
  exact he.symm

theorem bit_slice_filter_count (xs : List Int) (lo hi bit choice : Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) :
    SumLib.sum (fun i : Int => (lo ≤ i ∧ i < hi) ∧ BitAt (Znth i xs 0) bit=choice) (fun _=>1)=
      Zlength ((sublist lo hi xs).filter (BitIs bit choice)) := by
  rw[←slice_bit_count xs lo hi bit choice hl hh,←filter_count (BitIs bit choice) (sublist lo hi xs)]
  apply card_congr
  intro i
  simp only[BitIs,beq_iff_eq]

theorem slice_nested {A : Type} (d : A) (xs : List A) (outerlo outerhi lo hi : Int)
    (h : 0 ≤ outerlo ∧ outerlo ≤ lo ∧ lo ≤ hi ∧ hi ≤ outerhi ∧ outerhi ≤ Zlength xs) :
    sublist (lo-outerlo) (hi-outerlo) (sublist outerlo outerhi xs)=sublist lo hi xs := by
  have ho:=slice_length xs outerlo outerhi (by omega) h.2.2.2.2
  apply (list_ext _ _ d).mpr
  refine ⟨?_,?_⟩
  · rw[slice_length _ (lo-outerlo) (hi-outerlo) (by omega) (by omega),slice_length xs lo hi (by omega) (by omega)];omega
  · intro j hj
    rw[slice_length _ (lo-outerlo) (hi-outerlo) (by omega) (by omega)] at hj
    rw[Znth_sublist d (lo-outerlo) j (hi-outerlo) _ (by omega) (by omega),
      Znth_sublist d outerlo (j+(lo-outerlo)) outerhi xs h.1 (by omega),
      Znth_sublist d lo j hi xs (by omega) (by omega)]
    congr 1;omega

theorem slice_restrict_equal {A : Type} (d : A) (xs ys : List A) (outerlo outerhi lo hi : Int)
    (hx : 0 ≤ outerlo ∧ outerlo ≤ lo ∧ lo ≤ hi ∧ hi ≤ outerhi ∧ outerhi ≤ Zlength xs)
    (hy : outerhi ≤ Zlength ys) (he : sublist outerlo outerhi xs=sublist outerlo outerhi ys) :
    sublist lo hi xs=sublist lo hi ys := by
  rw[←slice_nested d xs outerlo outerhi lo hi hx,←slice_nested d ys outerlo outerhi lo hi ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hy⟩,he]

theorem materialized_partition (before partitioned : List Int) (scratch : List (Option Int)) (l r bit : Int)
    (hl : 0 ≤ l ∧ l ≤ r) (hr : r ≤ Zlength before) (hsc : Zlength scratch=Zlength before)
    (hpl : Zlength partitioned=r-l)
    (hp : ∀ k,l ≤ k ∧ k < r → Znth k scratch none=some (Znth (k-l) partitioned 0))
    (hs : StablePartitionPrefix before scratch l r bit r r 1) :
    partitioned=(sublist l r before).filter (BitIs bit 0)++(sublist l r before).filter (BitIs bit 1) := by
  have hinit:=hs.resolve_left (by intro h;have he:=h.1;omega) |>.2
  have hfl:=filter_partition_length (sublist l r before) bit
  rw[slice_length before l r hl hr] at hfl
  apply (list_ext _ _ 0).mpr
  refine ⟨hpl.trans hfl.symm,?_⟩
  intro j hj
  have hjr:l ≤ j+l ∧ j+l < r:=by omega
  have h1:=hp (j+l) hjr
  have h2:=initialized_slice_pointwise scratch l r _ none hl (by omega) hinit (j+l) hjr
  simp only[Int.add_sub_cancel] at h1 h2
  exact Option.some.inj (h1.symm.trans h2)

theorem effect_shape_compose (before partition_before partitioned first_after after : List Int)
    (counted first final : List (List Int)) (l mid r bit : Int)
    (hl : 0 ≤ l ∧ l ≤ mid) (hm : mid ≤ r) (hr : r ≤ Zlength before)
    (hc : PartitionCopyBack before partition_before partitioned l r r)
    (hleft : SolveEffect partition_before first_after counted first l mid bit)
    (hright : SolveEffect first_after after first final mid r bit) :
    Zlength after=Zlength before ∧ sublist 0 l after=sublist 0 l before ∧
    sublist r (Zlength before) after=sublist r (Zlength before) before ∧
    (sublist l r before).Perm (sublist l r after) := by
  obtain ⟨hpl,hpartlen,hcopy_pre,hcopy_seg,hcopy_post,hcopy_perm⟩:=hc
  have hfl:=hleft.1
  have hal:=hright.1
  have hleft_pre:=hleft.2.1
  have hleft_post:=hleft.2.2.1
  have hright_pre:=hright.2.1
  have hright_post:=hright.2.2.1
  have hfinal_pre:=slice_restrict_equal 0 after first_after 0 mid 0 l (by omega) (by omega) hright_pre
  have hfirst_post:=slice_restrict_equal 0 first_after partition_before mid (Zlength partition_before) r (Zlength before)
    (by omega) (le_refl _) hleft_post
  have hfinal_left:=slice_restrict_equal 0 after first_after 0 mid l mid (by omega) (by omega) hright_pre
  have hfirst_right:=slice_restrict_equal 0 first_after partition_before mid (Zlength partition_before) mid r
    (by omega) (le_refl _) hleft_post
  have hpart_seg : sublist l r partition_before=partitioned := hcopy_seg.trans (sublist_self partitioned (r-l) hpartlen.symm)
  have hplr : (sublist l r partition_before).Perm (sublist l r first_after) := by
    rw[sublist_split l r mid partition_before hl (by omega),sublist_split l r mid first_after hl (by omega),hfirst_right]
    exact (hleft.2.2.2.1).append (List.Perm.refl _)
  have hflr : (sublist l r first_after).Perm (sublist l r after) := by
    rw[sublist_split l r mid first_after hl (by omega),sublist_split l r mid after hl (by omega),hfinal_left]
    exact (List.Perm.refl _).append (hright.2.2.2.1)
  refine ⟨by omega,hfinal_pre.trans (hleft_pre.trans hcopy_pre),?_,?_⟩
  · rw[hfl,hpl] at hright_post
    exact hright_post.trans (hfirst_post.trans hcopy_post)
  · rw[←hpart_seg] at hcopy_perm
    exact hcopy_perm.trans (hplr.trans hflr)


theorem compose_cost_delta (before partition_before first_after after : List Int)
    (initial counted first final : List (List Int)) (l mid r bit zeros ones : Int)
    (hcount : SolveCountPrefix before initial counted l r bit zeros ones)
    (hleft : SolveEffect partition_before first_after counted first l mid (bit-1))
    (hright : SolveEffect first_after after first final mid r (bit-1))
    (hleftseg : sublist l mid partition_before=(sublist l r before).filter (BitIs bit 0))
    (hrightseg : sublist mid r first_after=(sublist l r before).filter (BitIs bit 1)) :
    ∀ b choice,0 ≤ b ∧ b < 30 → 0 ≤ choice ∧ choice < 2 →
      ((0 ≤ b ∧ b ≤ bit) ∧ ∃ delta,BitContribution (sublist l r before) bit b choice delta ∧
        CostAt final b choice=CostAt initial b choice+delta) ∨
      (¬(0 ≤ b ∧ b ≤ bit) ∧ CostAt final b choice=CostAt initial b choice) := by
  intro b choice hb hc
  have h0:=hcount.2.2.2.2.2 b choice hb hc
  have h1:=hleft.2.2.2.2.2.2.2.1 b choice hb hc
  have h2:=hright.2.2.2.2.2.2.2.1 b choice hb hc
  by_cases he : b=bit
  · subst b
    obtain ⟨delta,hd,hcost⟩:=(h0.resolve_right (by intro h;exact h.1 rfl)).2
    have he1:=(h1.resolve_left (by intro h;have hn:=h.1;omega)).2
    have he2:=(h2.resolve_left (by intro h;have hn:=h.1;omega)).2
    exact Or.inl ⟨⟨hb.1,le_refl _⟩,delta,hd,by omega⟩
  · have hcost0:=(h0.resolve_left (by intro h;exact he h.1)).2
    by_cases hlo : b ≤ bit-1
    · obtain ⟨d1,hd1,hcost1⟩:=(h1.resolve_right (by intro h;exact h.1 ⟨hb.1,hlo⟩)).2
      obtain ⟨d2,hd2,hcost2⟩:=(h2.resolve_right (by intro h;exact h.1 ⟨hb.1,hlo⟩)).2
      rw[hleftseg] at hd1
      rw[hrightseg] at hd2
      exact Or.inl ⟨⟨hb.1,by omega⟩,d1+d2,contribution_partition _ bit b choice d1 d2 (by omega) hd1 hd2,by omega⟩
    · have hcost1:=(h1.resolve_left (by intro h;have hn:=h.1;omega)).2
      have hcost2:=(h2.resolve_left (by intro h;have hn:=h.1;omega)).2
      exact Or.inr ⟨by omega,by omega⟩

theorem solve_effect_compose (before partition_before partitioned first_after after : List Int)
    (scratch : List (Option Int)) (initial counted first final : List (List Int)) (l mid r bit zeros ones : Int)
    (hl : 0 ≤ l ∧ l ≤ mid) (hm : mid ≤ r) (hr : r ≤ Zlength before)
    (hsc : Zlength scratch=Zlength before) (hpl : Zlength partitioned=r-l)
    (hpoint : ∀ k,l ≤ k ∧ k < r → Znth k scratch none=some (Znth (k-l) partitioned 0))
    (hmid : mid=l+zeros) (hcount : SolveCountPrefix before initial counted l r bit zeros ones)
    (hstable : StablePartitionPrefix before scratch l r bit r r 1)
    (hcopy : PartitionCopyBack before partition_before partitioned l r r)
    (hleft : SolveEffect partition_before first_after counted first l mid (bit-1))
    (hright : SolveEffect first_after after first final mid r (bit-1)) :
    SolveEffect before after initial final l r bit := by
  have hmat:=materialized_partition before partitioned scratch l r bit (by omega) hr hsc hpl hpoint hstable
  have hz:=hcount.1
  rw[bit_slice_filter_count before l r bit 0 (by omega) hr] at hz
  have h0len : Zlength ((sublist l r before).filter (BitIs bit 0))=mid-l := by omega
  have hflen:=filter_partition_length (sublist l r before) bit
  rw[Zlength_app,slice_length before l r (by omega) hr] at hflen
  have h1len : Zlength ((sublist l r before).filter (BitIs bit 1))=r-mid := by omega
  have hpbl:=hcopy.1
  have hfal:=hleft.1
  have hpartseg : sublist l r partition_before=partitioned :=
    hcopy.2.2.2.1.trans (sublist_self partitioned (r-l) hpl.symm)
  have hleftseg : sublist l mid partition_before=(sublist l r before).filter (BitIs bit 0) := by
    rw[←slice_nested 0 partition_before l r l mid (by omega),hpartseg,hmat,Int.sub_self,←h0len,sublist_app_exact1]
  have hrightseg0 : sublist mid r partition_before=(sublist l r before).filter (BitIs bit 1) := by
    rw[←slice_nested 0 partition_before l r mid r (by omega),hpartseg,hmat]
    rw[sublist_split_app_r (mid-l) (r-l) (mid-l) _ _ h0len (by omega),Int.sub_self]
    apply sublist_self
    omega
  have hrightseg : sublist mid r first_after=(sublist l r before).filter (BitIs bit 1) := by
    have he:=slice_restrict_equal 0 first_after partition_before mid (Zlength partition_before) mid r
      (by omega) (le_refl _) hleft.2.2.1
    exact he.trans hrightseg0
  have hshape:=effect_shape_compose before partition_before partitioned first_after after counted first final l mid r (bit-1)
    hl hm hr hcopy hleft hright
  have hdelta:=compose_cost_delta before partition_before first_after after initial counted first final l mid r bit zeros ones
    hcount hleft hright hleftseg hrightseg
  refine ⟨hshape.1,hshape.2.1,hshape.2.2.1,hshape.2.2.2,hcount.2.2.1,hright.2.2.2.2.2.1,?_,hdelta,?_⟩
  · intro b hb
    exact ⟨(hcount.2.2.2.2.1 b hb).1,(hright.2.2.2.2.2.2.1 b hb).2⟩
  · rintro ⟨hlzero,hrfull,hbit,hzero⟩
    refine ⟨hright.2.2.2.2.2.1,?_,?_⟩
    · intro b hb;exact (hright.2.2.2.2.2.2.1 b hb).2
    · intro b choice hb hc
      have hlow:0 ≤ b ∧ b ≤ bit:=by omega
      obtain ⟨delta,hd,hval⟩:=(hdelta b choice hb hc).resolve_right (by intro h;exact h.1 hlow) |>.2
      rw[hlzero,hrfull,hbit,sublist_self before _ rfl] at hd
      rw[hzero b choice hb hc,Int.zero_add] at hval
      rw[hval];exact hd


theorem bit_at_nat (value bit : Nat) : BitAt (value:Int) (bit:Int)=if value.testBit bit then 1 else 0 := by
  have hs : Z.shiftr (value:Int) (bit:Int)=(value >>> bit : Nat) := by
    cases bit with
    | zero => rfl
    | succ bit => rfl
  unfold BitAt
  rw[hs]
  change ((value >>> bit &&& 1 : Nat):Int)=_
  rw[Nat.and_one_is_mod]
  have hmod:=Nat.mod_lt (value >>> bit) (by omega : 0<2)
  simp only[Nat.testBit,Nat.one_and_eq_mod_two]
  by_cases h:(value >>> bit)%2=0
  · simp only[h,bne_self_eq_false,Bool.false_eq_true,ite_false,Nat.cast_zero]
  · have he:(value >>> bit)%2=1:=by omega
    rw[he];rfl

theorem bit_at_nat_eq (value bit : Nat) :
    (BitAt (value:Int) (bit:Int)=1 ↔ value.testBit bit=true) ∧
    (BitAt (value:Int) (bit:Int)=0 ↔ value.testBit bit=false) := by
  rw[bit_at_nat]
  cases value.testBit bit <;> norm_num

theorem nat_highest_difference (a b upper : Nat) (ha:a<2^upper) (hb:b<2^upper) (hne:a≠b) :
    ∃ bit, bit<upper ∧ a.testBit bit≠b.testBit bit ∧ ∀ k,bit<k → a.testBit k=b.testBit k := by
  obtain ⟨bit,hbit,hhigher⟩:=Nat.exists_most_significant_bit (Nat.xor_ne_zero_iff.mpr hne)
  rw[Nat.testBit_xor] at hbit
  have hd:a.testBit bit≠b.testBit bit:=by
    intro he;rw[he,Bool.xor_self] at hbit;contradiction
  have ht:bit<upper:=by
    by_contra hn
    have hp:2^upper≤(2:Nat)^bit:=Nat.pow_le_pow_right (by omega) (by omega)
    have hza:=Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hp)
    have hzb:=Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hp)
    exact hd (hza.trans hzb.symm)
  refine ⟨bit,ht,hd,?_⟩
  intro k hk
  have he:=hhigher k hk
  rw[Nat.testBit_xor] at he
  cases h1:a.testBit k <;> cases h2:b.testBit k <;> simp only[h1,h2,Bool.xor_false,Bool.false_xor,Bool.xor_true,Bool.true_xor,Bool.not_true,Bool.not_false] at he ⊢ <;> contradiction

theorem nat_xor_order (a b x bit : Nat) (hd:a.testBit bit≠b.testBit bit)
    (hh:∀ k,bit<k → a.testBit k=b.testBit k) :
    (a ^^^ x > b ^^^ x) ↔
      ((x.testBit bit=false ∧ a.testBit bit=true ∧ b.testBit bit=false) ∨
       (x.testBit bit=true ∧ a.testBit bit=false ∧ b.testBit bit=true)) := by
  have hhigh : ∀ k,bit<k → (a ^^^ x).testBit k=(b ^^^ x).testBit k := by
    intro k hk;rw[Nat.testBit_xor,Nat.testBit_xor,hh k hk]
  cases ha:a.testBit bit <;> cases hb:b.testBit bit <;> cases hx:x.testBit bit
  all_goals simp only[ha,hb,hx,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,true_and,false_and,or_false,false_or,and_self,iff_true,iff_false] at hd ⊢
  all_goals try contradiction
  all_goals first
    | exact Nat.lt_of_testBit bit (by rw[Nat.testBit_xor,hb,hx];rfl) (by rw[Nat.testBit_xor,ha,hx];rfl) (fun k hk=>(hhigh k hk).symm)
    | exact not_lt_of_ge (Nat.le_of_lt (Nat.lt_of_testBit bit (by rw[Nat.testBit_xor,ha,hx];rfl) (by rw[Nat.testBit_xor,hb,hx];rfl) hhigh))


theorem bit_at_high (a bit : Int) (ha:0≤a ∧ a<1073741824) (hbit:30≤bit) : BitAt a bit=0 := by
  lift a to Nat using ha.1 with a
  lift bit to Nat using (by omega : 0≤bit) with bit
  rw[bit_at_nat]
  have ha':a<2^30:=by norm_num at ha ⊢;omega
  have hp:(2:Nat)^30≤2^bit:=Nat.pow_le_pow_right (by omega) (by omega)
  rw[Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha' hp)];rfl

theorem bit_xor_order (a b x bit : Int) (ha:0≤a) (hb:0≤b) (hx:0≤x) (hbit:0≤bit)
    (hd:BitAt a bit≠BitAt b bit) (hh:∀ k,bit<k → BitAt a k=BitAt b k) :
    (Z.lxor a x > Z.lxor b x) ↔
      ((BitAt x bit=0 ∧ BitAt a bit=1 ∧ BitAt b bit=0) ∨
       (BitAt x bit=1 ∧ BitAt a bit=0 ∧ BitAt b bit=1)) := by
  lift a to Nat using ha with a
  lift b to Nat using hb with b
  lift x to Nat using hx with x
  lift bit to Nat using hbit with bit
  have hd':a.testBit bit≠b.testBit bit:=by
    intro he;apply hd;rw[bit_at_nat,bit_at_nat,he]
  have hh':∀ k,bit<k → a.testBit k=b.testBit k:=by
    intro k hk
    have he:=hh (k:Int) (by exact_mod_cast hk)
    rw[bit_at_nat,bit_at_nat] at he
    cases h1:a.testBit k <;> cases h2:b.testBit k <;> simp only[h1,h2,Bool.false_eq_true,ite_false,ite_true] at he ⊢ <;> contradiction
  have hn:=nat_xor_order a b x bit hd' hh'
  change ((a ^^^ x : Nat):Int)>((b ^^^ x : Nat):Int) ↔ _
  have hcast : ((a ^^^ x : Nat):Int)>((b ^^^ x : Nat):Int) ↔ a ^^^ x>b ^^^ x := by omega
  rw[hcast,hn,bit_at_nat,bit_at_nat,bit_at_nat]
  cases a.testBit bit <;> cases b.testBit bit <;> cases x.testBit bit <;> norm_num

def PairAt (a b x bit : Int) : Prop :=
  (∀ k,bit<k ∧ k≤29 → BitAt a k=BitAt b k) ∧
    ((BitAt x bit=0 ∧ BitAt a bit=1 ∧ BitAt b bit=0) ∨
     (BitAt x bit=1 ∧ BitAt a bit=0 ∧ BitAt b bit=1))

theorem pair_at_diff (a b x bit : Int) (h:PairAt a b x bit) : BitAt a bit≠BitAt b bit := by
  rcases h.2 with ⟨_,ha,hb⟩|⟨_,ha,hb⟩ <;> omega

theorem pair_at_unique (a b x bit other : Int) (hb:bit<30) (ho:other<30)
    (h:PairAt a b x bit) (hother:PairAt a b x other) : bit=other := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with he|he
  · exact pair_at_diff a b x other hother (h.1 other ⟨he,by omega⟩)
  · exact pair_at_diff a b x bit h (hother.1 bit ⟨he,by omega⟩)

theorem pair_at_inversion (a b x bit : Int) (ha:0≤a ∧ a<1073741824)
    (hb:0≤b ∧ b<1073741824) (hx:0≤x) (hbit:0≤bit) (h:PairAt a b x bit) : Z.lxor a x>Z.lxor b x := by
  apply (bit_xor_order a b x bit ha.1 hb.1 hx hbit (pair_at_diff a b x bit h) ?_).mpr h.2
  intro k hk
  by_cases hl:k≤29
  · exact h.1 k ⟨hk,hl⟩
  · rw[bit_at_high a k ha (by omega),bit_at_high b k hb (by omega)]

theorem pair_inversion_partition (a b x : Int) (ha:0≤a ∧ a<1073741824)
    (hb:0≤b ∧ b<1073741824) (hx:0≤x) :
    (Z.lxor a x>Z.lxor b x) ↔ ∃! bit, (0≤bit ∧ bit<30) ∧ PairAt a b x bit := by
  constructor
  · intro hi
    have hne:a≠b:=by intro he;rw[he] at hi;omega
    lift a to Nat using ha.1 with a
    lift b to Nat using hb.1 with b
    have ha':a<2^30:=by norm_num at ha ⊢;omega
    have hb':b<2^30:=by norm_num at hb ⊢;omega
    obtain ⟨bit,hbit,hd,hh⟩:=nat_highest_difference a b 30 ha' hb' (by exact_mod_cast hne)
    have hd':BitAt (a:Int) (bit:Int)≠BitAt (b:Int) (bit:Int):=by
      rw[bit_at_nat,bit_at_nat]
      cases h1:a.testBit bit <;> cases h2:b.testBit bit <;> simp only[h1,h2] at hd ⊢ <;> norm_num at *
    have hh':∀ k,(bit:Int)<k → BitAt (a:Int) k=BitAt (b:Int) k:=by
      intro k hk
      lift k to Nat using (by omega : 0≤k) with k
      rw[bit_at_nat,bit_at_nat,hh k (by exact_mod_cast hk)]
    have hv:PairAt (a:Int) (b:Int) x (bit:Int):=⟨fun k hk=>hh' k hk.1,
      (bit_xor_order _ _ x (bit:Int) (by omega) (by omega) hx (by omega) hd' hh').mp hi⟩
    refine ⟨(bit:Int),⟨⟨by omega,by exact_mod_cast hbit⟩,hv⟩,?_⟩
    intro other ho
    exact pair_at_unique _ _ x other (bit:Int) ho.1.2 (by exact_mod_cast hbit) ho.2 hv
  · rintro ⟨bit,hbit,_⟩
    exact pair_at_inversion a b x bit ha hb hx hbit.1.1 hbit.2

theorem sum_as_finset {A : Type} (P : A → Prop) [SumLib.Finite P] (f : A → Int) :
    SumLib.sum P f=Finset.sum (SumLib.enum (P:=P)).toFinset f := by
  rw[List.sum_toFinset f SumLib.enum_nodup]
  unfold SumLib.sum
  change (SumLib.enum (P:=P)).foldr (fun x acc=>f x+acc) 0=((SumLib.enum (P:=P)).map f).sum
  generalize SumLib.enum (P:=P)=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only[List.foldr_cons,List.map_cons,List.sum_cons,ih]

theorem sum_independent {A : Type} (P : A → Prop) (first second : SumLib.Finite P) (f : A → Int) :
    @SumLib.sum A P first f=@SumLib.sum A P second f := by
  rw[@sum_as_finset A P first f,@sum_as_finset A P second f]
  congr 1
  ext a
  simp only[List.mem_toFinset,←SumLib.enum_ok]

theorem sum_on_finset {A : Type} (P : A → Prop) [SumLib.Finite P] (f : A → Int)
    (s : Finset A) (h:∀ a,P a → a∈s) :
    SumLib.sum P f=Finset.sum s (fun a=>if P a then f a else 0) := by
  rw[sum_as_finset]
  calc
    _=Finset.sum (s.filter P) f := by
      congr 1;ext a
      simp only[List.mem_toFinset,←SumLib.enum_ok,Finset.mem_filter]
      exact ⟨fun hp=>⟨h a hp,hp⟩,fun hp=>hp.2⟩
    _=_ := Finset.sum_filter _ _


theorem range_as_finset (lo hi : Int) (f : Int → Int) :
    SumLib.sum (fun b=>lo≤b ∧ b<hi) f=Finset.sum (Finset.Ico lo hi) f := by
  rw[sum_as_finset]
  congr 1;ext b
  simp only[List.mem_toFinset,←SumLib.enum_ok,Finset.mem_Ico]

noncomputable def PairSpace (input : List Int) : Finset (Int × Int) :=
  (Finset.Ico 0 (Zlength input)).product (Finset.Ico 0 (Zlength input))

theorem pair_space_mem (input : List Int) (p : Int × Int) :
    p∈PairSpace input ↔ (0≤p.1 ∧ p.1<Zlength input) ∧ (0≤p.2 ∧ p.2<Zlength input) := by
  simp only[PairSpace,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Ico]

theorem contribution_pair_sum (input : List Int) (bit x count : Int)
    (h:BitContribution input 29 bit (BitAt x bit) count) :
    count=Finset.sum (PairSpace input) (fun p=>if p.1<p.2 ∧ PairAt (Znth p.1 input 0) (Znth p.2 input 0) x bit then 1 else 0) := by
  rw[h]
  rw[sum_on_finset _ _ (PairSpace input) (fun p hp=>(pair_space_mem input p).mpr hp.1)]
  apply Finset.sum_congr rfl
  intro p hp
  have hbound:=(pair_space_mem input p).mp hp
  simp only[hbound,true_and,SameHigherBits,PairAt]
  split_ifs <;> rfl

theorem inversion_pair_sum (input : List Int) (x count : Int) (h:Inversions input x count) :
    count=Finset.sum (PairSpace input) (fun p=>if p.1<p.2 ∧ Z.lxor (Znth p.1 input 0) x>Z.lxor (Znth p.2 input 0) x then 1 else 0) := by
  rw[h]
  rw[sum_on_finset _ _ (PairSpace input) (fun p hp=>(pair_space_mem input p).mpr hp.1)]
  apply Finset.sum_congr rfl
  intro p hp
  have hbound:=(pair_space_mem input p).mp hp
  simp only[hbound,true_and]

theorem pair_bit_sum (a b x : Int) (ha:0≤a ∧ a<1073741824) (hb:0≤b ∧ b<1073741824) (hx:0≤x) :
    Finset.sum (Finset.Ico (0:Int) 30) (fun bit=>if PairAt a b x bit then (1:Int) else 0)=
      if Z.lxor a x>Z.lxor b x then 1 else 0 := by
  by_cases hi:Z.lxor a x>Z.lxor b x
  · rw[if_pos hi]
    obtain ⟨bit,⟨hbit,hp⟩,hu⟩:=(pair_inversion_partition a b x ha hb hx).mp hi
    rw[Finset.sum_eq_single bit]
    · rw[if_pos hp]
    · intro other ho hne
      rw[if_neg]
      intro hp';exact hne (hu other ⟨Finset.mem_Ico.mp ho,hp'⟩)
    · intro hn;exact False.elim (hn (Finset.mem_Ico.mpr hbit))
  · rw[if_neg hi]
    apply Finset.sum_eq_zero
    intro bit hbit
    rw[if_neg]
    intro hp;exact hi (pair_at_inversion a b x bit ha hb hx (Finset.mem_Ico.mp hbit).1 hp)

theorem cost_sum_inversions (input : List Int) (costs : List (List Int)) (x : Int)
    (hinput:∀ i,0≤i ∧ i<Zlength input → 0≤Znth i input 0 ∧ Znth i input 0≤1000000000)
    (hc:CostTable input costs) (hx:0≤x) :
    Inversions input x (SumLib.sum (fun b:Int=>0≤b ∧ b<30) (fun b=>CostAt costs b (BitAt x b))) := by
  have hcost : ∀ b,0≤b ∧ b<30 →
      CostAt costs b (BitAt x b)=Finset.sum (PairSpace input) (fun p=>if p.1<p.2 ∧ PairAt (Znth p.1 input 0) (Znth p.2 input 0) x b then 1 else 0) := by
    intro b hb
    apply contribution_pair_sum
    exact hc.2.2 b (BitAt x b) hb (by rcases bit_binary x b with h|h <;> omega)
  unfold Inversions
  have hrhs:=inversion_pair_sum input x _ rfl
  trans Finset.sum (PairSpace input) (fun p=>if p.1<p.2 ∧ Z.lxor (Znth p.1 input 0) x>Z.lxor (Znth p.2 input 0) x then 1 else 0)
  · rw[range_as_finset]
    calc
      (Finset.sum (Finset.Ico (0:Int) 30) (fun b=>CostAt costs b (BitAt x b)))=Finset.sum (Finset.Ico (0:Int) 30) (fun b=>Finset.sum (PairSpace input) (fun p=>if p.1<p.2 ∧ PairAt (Znth p.1 input 0) (Znth p.2 input 0) x b then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro b hb;exact hcost b (Finset.mem_Ico.mp hb)
      _=Finset.sum (PairSpace input) (fun p=>Finset.sum (Finset.Ico (0:Int) 30) (fun b=>if p.1<p.2 ∧ PairAt (Znth p.1 input 0) (Znth p.2 input 0) x b then 1 else 0)) := Finset.sum_comm
      _=_ := by
        apply Finset.sum_congr rfl
        intro p hp
        have hbound:=(pair_space_mem input p).mp hp
        have ha:=hinput p.1 hbound.1
        have hb:=hinput p.2 hbound.2
        by_cases hij:p.1<p.2
        · simp only[hij,true_and]
          exact pair_bit_sum _ _ x ⟨ha.1,by omega⟩ ⟨hb.1,by omega⟩ hx
        · simp only[hij,false_and,ite_false,Finset.sum_const_zero]
  · exact hrhs.symm

theorem inversion_bounds (input : List Int) (x count : Int) (h:Inversions input x count) :
    0≤count ∧ count≤Zlength input*Zlength input := by
  have hlo:0≤count:=by rw[h];exact SumLib.sum_nonneg _ _ (by intro p hp;omega)
  have hn:=Zlength_nonneg input
  have hs:=inversion_pair_sum input x count h
  have hle:count≤Finset.sum (PairSpace input) (fun _=>(1:Int)):=by
    rw[hs];apply Finset.sum_le_sum;intro p hp;split_ifs <;> omega
  have hcard : (PairSpace input).card=(Zlength input).toNat*(Zlength input).toNat:=by
    simp only[PairSpace,Finset.product_eq_sprod,Finset.card_product,Int.card_Ico,Int.sub_zero]
  simp only[Finset.sum_const,nsmul_eq_mul,Int.mul_one,hcard,Nat.cast_mul,Int.toNat_of_nonneg hn] at hle
  exact ⟨hlo,hle⟩

theorem filtered_sum (lo hi : Int) (P : Int → Prop) (f : Int → Int) :
    SumLib.sum (fun i:Int=>(lo≤i ∧ i<hi) ∧ P i) f=
      SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>if P i then f i else 0) := by
  classical
  simp only[SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:P x
    · simp only[List.filter_cons,h,decide_true,ite_true,List.foldr_cons,ih]
    · simp only[List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false,List.foldr_cons,ih,Int.zero_add]

def NatMask (choose : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => NatMask choose n+(if choose n then 2^n else 0)

theorem nat_mask_bound (choose : Nat → Bool) (n : Nat) : NatMask choose n<2^n := by
  induction n with
  | zero => change (0:Nat)<1;omega
  | succ n ih =>
    rw[NatMask,pow_succ]
    cases choose n <;> simp only[Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem nat_mask_bit (choose : Nat → Bool) (n k : Nat) :
    (NatMask choose n).testBit k=(decide (k<n) && choose k) := by
  induction n with
  | zero => simp only[NatMask,Nat.zero_testBit,Nat.not_lt_zero,decide_false,Bool.false_and]
  | succ n ih =>
    rw[NatMask]
    cases hc:choose n
    · simp only[hc,Bool.false_eq_true,ite_false,Nat.add_zero]
      rw[ih]
      by_cases he:k=n
      · subst k;simp only[hc,Bool.and_false]
      · have he':(k<n)↔(k<n+1):=by omega
        simp only[he']
    · simp only[hc,ite_true]
      have hor:NatMask choose n+2^n=NatMask choose n ||| 2^n:=by
        have he:=Nat.two_pow_add_eq_or_of_lt (nat_mask_bound choose n) 1
        simpa only[Nat.mul_one,Nat.add_comm,Nat.or_comm] using he
      rw[hor,Nat.testBit_or,ih,Nat.testBit_two_pow]
      by_cases he:k=n
      · subst k;simp only[hc,decide_true,Bool.or_true,Nat.lt_succ_self,Bool.and_true]
      · have he':(k<n)↔(k<n+1):=by omega
        simp only[Ne.symm he,decide_false,Bool.or_false,he']

theorem nat_mask_lower (choose : Nat → Bool) (n y : Nat)
    (h:∀ k,k<n → choose k=true → y.testBit k=true) : NatMask choose n≤y := by
  apply Nat.le_of_testBit
  intro k hk
  rw[nat_mask_bit,Bool.and_eq_true,decide_eq_true_eq] at hk
  exact h k hk.1 hk.2

theorem mask_sum_nat (P : Int → Prop) (n : Nat) :
    SumLib.sum (fun i:Int=>(0≤i ∧ i<(n:Int)) ∧ P i) (fun i=>Z.pow 2 i)=
      (NatMask (fun k=>decide (P (k:Int))) n:Int) := by
  rw[filtered_sum]
  induction n with
  | zero => exact SumLib.sum_Z_range_empty 0 0 _ (le_refl _)
  | succ n ih =>
    rw[Nat.cast_succ,SumLib.sum_Z_range_extend_right 0 (n:Int) _ (by omega),ih,NatMask,Nat.cast_add]
    congr 1
    by_cases h:P (n:Int)
    · simp only[h,ite_true,decide_true]
      norm_num only[Z.pow,Int.natCast_pow]
    · simp only[h,ite_false,decide_false,Bool.false_eq_true,Nat.cast_zero]

theorem mask_sum_bounds (P : Int → Prop) (n : Int) (hn:0≤n) :
    let mask:=SumLib.sum (fun i:Int=>(0≤i ∧ i<n) ∧ P i) (fun i=>Z.pow 2 i)
    0≤mask ∧ mask<Z.pow 2 n := by
  cases n with
  | negSucc n => omega
  | ofNat n =>
    change _ ∧ _
    erw[mask_sum_nat P n]
    have hb:=nat_mask_bound (fun k=>decide (P (k:Int))) n
    constructor
    · omega
    · have he:Z.pow 2 (Int.ofNat n)=((2:Nat)^n:Int):=by norm_num only[Z.pow,Int.natCast_pow]
      rw[he]
      exact_mod_cast hb

theorem mask_sum_bit (P : Int → Prop) (n bit : Int) (hn:0≤n) (hb:0≤bit ∧ bit<n) :
    BitAt (SumLib.sum (fun i:Int=>(0≤i ∧ i<n) ∧ P i) (fun i=>Z.pow 2 i)) bit=
      if P bit then 1 else 0 := by
  cases n with
  | negSucc n => omega
  | ofNat n =>
    lift bit to Nat using hb.1 with bit
    erw[mask_sum_nat P n,bit_at_nat,nat_mask_bit]
    have hcast:Int.ofNat n=(n:Int):=rfl
    have hlt:bit<n:=by omega
    simp only[hlt,decide_true,Bool.true_and,decide_eq_true_eq]
  
theorem mask_sum_lower (P : Int → Prop) (n y : Int) (hn:0≤n) (hy:0≤y)
    (h:∀ bit,0≤bit ∧ bit<n → P bit → BitAt y bit=1) :
    SumLib.sum (fun i:Int=>(0≤i ∧ i<n) ∧ P i) (fun i=>Z.pow 2 i)≤y := by
  cases n with
  | negSucc n => omega
  | ofNat n =>
    lift y to Nat using hy with y
    erw[mask_sum_nat P n]
    apply Int.ofNat_le.mpr
    apply nat_mask_lower
    intro k hk hp
    have hcast:Int.ofNat n=(n:Int):=rfl
    exact (bit_at_nat_eq y k).1.mp (h (k:Int) ⟨by omega,by omega⟩ (of_decide_eq_true hp))
theorem cost_nonneg (input : List Int) (costs : List (List Int)) (b choice : Int)
    (h:CostTable input costs) (hb:0≤b ∧ b<30) (hc:0≤choice ∧ choice<2) : 0≤CostAt costs b choice := by
  rw[h.2.2 b choice hb hc]
  exact SumLib.sum_nonneg _ _ (by intro p hp;omega)

theorem min_le_cost_bit (costs : List (List Int)) (b x : Int) :
    min (CostAt costs b 0) (CostAt costs b 1)≤CostAt costs b (BitAt x b) := by
  rcases bit_binary x b with h|h
  · rw[h];exact min_le_left _ _
  · rw[h];exact min_le_right _ _

theorem choice_init (input : List Int) (costs : List (List Int)) (h:CostTable input costs) :
    XorChoicePrefix input costs 0 0 0 := by
  refine ⟨h,?_,?_⟩
  · symm;apply sum_empty;intro b hb;omega
  · symm;apply sum_empty;intro b hb;omega

theorem choice_step_add (input : List Int) (costs : List (List Int)) (b inv x : Int)
    (hb:0≤b) (h:XorChoicePrefix input costs b inv x) :
    XorChoicePrefix input costs (b+1) (inv+min (CostAt costs b 0) (CostAt costs b 1))
      (x+if CostAt costs b 1<CostAt costs b 0 then Z.pow 2 b else 0) := by
  refine ⟨h.1,?_,?_⟩
  · rw[SumLib.sum_Z_range_extend_right 0 b _ hb,h.2.1]
  · rw[filtered_sum,SumLib.sum_Z_range_extend_right 0 b _ hb,←filtered_sum,h.2.2]
    congr 1
    by_cases hp:CostAt costs b 1<CostAt costs b 0 <;> simp only[hp,ite_true,ite_false]

theorem choice_mask_bounds (input : List Int) (costs : List (List Int)) (b inv x : Int)
    (hb:0≤b ∧ b≤30) (h:XorChoicePrefix input costs b inv x) : 0≤x ∧ x<1073741824 := by
  have hx:=mask_sum_bounds (fun bit=>CostAt costs bit 1<CostAt costs bit 0) b hb.1
  rw[←h.2.2] at hx
  have hp:Z.pow 2 b≤1073741824:=by
    lift b to Nat using hb.1 with b
    have he:(2:Nat)^b≤2^30:=Nat.pow_le_pow_right (by omega) (by omega)
    change (2:Int)^b≤1073741824
    exact_mod_cast he
  exact ⟨hx.1,lt_of_lt_of_le hx.2 hp⟩

theorem bit_at_zero (bit : Int) (hbit:0≤bit) : BitAt 0 bit=0 := by
  lift bit to Nat using hbit with bit
  rw[show (0:Int)=(0:Nat) from rfl,bit_at_nat,Nat.zero_testBit];rfl

theorem choice_count_bounds (input : List Int) (costs : List (List Int)) (b inv x : Int)
    (hinput:∀ i,0≤i ∧ i<Zlength input → 0≤Znth i input 0 ∧ Znth i input 0≤1000000000)
    (hb:0≤b ∧ b≤30) (h:XorChoicePrefix input costs b inv x) :
    0≤inv ∧ inv≤Zlength input*Zlength input := by
  let f:=fun bit=>min (CostAt costs bit 0) (CostAt costs bit 1)
  have hf:∀ bit,0≤bit ∧ bit<30 → 0≤f bit:=by
    intro bit hbit
    exact le_min (cost_nonneg input costs bit 0 h.1 hbit (by omega)) (cost_nonneg input costs bit 1 h.1 hbit (by omega))
  have hlo:0≤inv:=by
    rw[h.2.1];apply SumLib.sum_nonneg;intro bit hbit;exact hf bit (by omega)
  have hrest:0≤SumLib.sum (fun bit:Int=>b≤bit ∧ bit<30) f:=
    SumLib.sum_nonneg _ _ (fun bit hbit=>hf bit (by omega))
  have hsplit:=SumLib.sum_Z_range_split 0 b 30 f hb
  have hle:=SumLib.sum_le (fun bit:Int=>0≤bit ∧ bit<30) f (fun bit=>CostAt costs bit (BitAt 0 bit))
    (fun bit _=>min_le_cost_bit costs bit 0)
  have hbound:=inversion_bounds input 0 _ (cost_sum_inversions input costs 0 hinput h.1 (le_refl _))
  have hinv:inv=SumLib.sum (fun bit:Int=>0≤bit ∧ bit<b) f:=h.2.1
  omega

theorem choice_complete_inversions (input : List Int) (costs : List (List Int)) (inv x : Int)
    (hinput:∀ i,0≤i ∧ i<Zlength input → 0≤Znth i input 0 ∧ Znth i input 0≤1000000000)
    (h:XorChoicePrefix input costs 30 inv x) : Inversions input x inv := by
  have hx:=(choice_mask_bounds input costs 30 inv x (by omega) h).1
  have hi:=cost_sum_inversions input costs x hinput h.1 hx
  have he:SumLib.sum (fun b:Int=>0≤b ∧ b<30) (fun b=>CostAt costs b (BitAt x b))=inv:=by
    rw[h.2.1]
    apply SumLib.sum_ext
    intro bit hbit
    have hv:=mask_sum_bit (fun bit=>CostAt costs bit 1<CostAt costs bit 0) 30 bit (by omega) hbit
    rw[←h.2.2] at hv
    rw[hv]
    by_cases hp:CostAt costs bit 1<CostAt costs bit 0
    · rw[if_pos hp,min_eq_right (le_of_lt hp)]
    · rw[if_neg hp,min_eq_left (by omega)]
  rw[he] at hi;exact hi

theorem choice_complete_spec (input : List Int) (costs : List (List Int)) (inv x : Int)
    (hinput:∀ i,0≤i ∧ i<Zlength input → 0≤Znth i input 0 ∧ Znth i input 0≤1000000000)
    (h:XorChoicePrefix input costs 30 inv x) : Spec input (inv,x) := by
  have hx:=(choice_mask_bounds input costs 30 inv x (by omega) h).1
  have hi:=choice_complete_inversions input costs inv x hinput h
  refine ⟨(inv,x),⟨⟨hx,hi⟩,?_⟩,rfl⟩
  rintro ⟨count,y⟩ ⟨hy,hiy⟩
  change inv<count ∨ (inv=count ∧ x≤y)
  have hysum:=cost_sum_inversions input costs y hinput h.1 hy
  have hcount:count=SumLib.sum (fun b:Int=>0≤b ∧ b<30) (fun b=>CostAt costs b (BitAt y b)):=hiy.trans hysum.symm
  have hle:=SumLib.sum_le (fun bit:Int=>0≤bit ∧ bit<30)
    (fun bit=>min (CostAt costs bit 0) (CostAt costs bit 1)) (fun bit=>CostAt costs bit (BitAt y bit))
    (fun bit _=>min_le_cost_bit costs bit y)
  rw[←h.2.1,←hcount] at hle
  by_cases hlt:inv<count
  · exact Or.inl hlt
  · have heq:inv=count:=by omega
    refine Or.inr ⟨heq,?_⟩
    let gap:=fun bit=>CostAt costs bit (BitAt y bit)-min (CostAt costs bit 0) (CostAt costs bit 1)
    have hg:∀ bit,0≤bit ∧ bit<30 → 0≤gap bit:=by
      intro bit _;have he:=min_le_cost_bit costs bit y;dsimp only[gap];omega
    have hgs:SumLib.sum (fun bit:Int=>0≤bit ∧ bit<30) gap=0:=by
      change SumLib.sum _ (fun bit=>CostAt costs bit (BitAt y bit)-min (CostAt costs bit 0) (CostAt costs bit 1))=0
      rw[SumLib.sum_sub,←hcount,←h.2.1,heq,Int.sub_self]
    rw[h.2.2]
    apply mask_sum_lower _ 30 y (by omega) hy
    intro bit hbit hselected
    have hz:=SumLib.sum_nonneg_eq_zero_elim (fun bit:Int=>0≤bit ∧ bit<30) gap hg hgs bit hbit
    dsimp only[gap] at hz
    rcases bit_binary y bit with hb|hb
    · rw[hb,min_eq_right (le_of_lt hselected)] at hz;omega
    · exact hb

theorem pow_two_nat (n : Nat) : Z.pow 2 (n:Int)=Int.ofNat ((2:Nat)^n) := by
  norm_num only[Z.pow,Int.ofNat_eq_coe,Int.natCast_pow]

theorem pow_two_le (lo hi : Int) (hl:0≤lo) (hh:lo≤hi) : Z.pow 2 lo≤Z.pow 2 hi := by
  lift lo to Nat using hl with lo
  lift hi to Nat using (by omega : 0≤hi) with hi
  rw[pow_two_nat,pow_two_nat]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 0<(2:Nat)) (show lo≤hi by omega))

theorem shift_one (bit : Int) (hb:0≤bit) : Z.shiftl 1 bit=Z.pow 2 bit := by
  cases bit with
  | negSucc bit => omega
  | ofNat bit => simp only[Z.shiftl,Z.pow,Int.shiftLeft_eq,Int.one_mul]

theorem lor_power (x bit : Int) (hx:0≤x ∧ x<Z.pow 2 bit) (hb:0≤bit) :
    Z.lor x (Z.pow 2 bit)=x+Z.pow 2 bit := by
  lift bit to Nat using hb with bit
  rw[pow_two_nat] at hx ⊢
  lift x to Nat using hx.1 with x
  have hcast:Int.ofNat ((2:Nat)^bit)=(((2:Nat)^bit:Nat):Int):=rfl
  have hnat:x<2^bit:=by omega
  have he:=Nat.two_pow_add_eq_or_of_lt hnat 1
  simp only[Nat.mul_one,Nat.add_comm,Nat.or_comm] at he
  change ((x ||| 2^bit:Nat):Int)=(x:Int)+((2^bit:Nat):Int)
  exact_mod_cast he.symm

theorem signed_shift_one (bit : Int) (hb:0≤bit ∧ bit<30) :
    SimpleC.SL.IntLib.signed_last_nbits (Z.shiftl 1 bit) 32=Z.pow 2 bit := by
  rw[shift_one bit hb.1]
  apply SimpleC.SL.IntLib.signed_last_nbits_eq
  · omega
  · have hp:=pow_two_le 0 bit (le_refl _) hb.1
    norm_num only[Z.pow] at hp
    have hu:=pow_two_le bit 30 hb.1 (by omega)
    norm_num only[Z.pow] at hu ⊢
    omega

theorem choice_step_one (input : List Int) (costs : List (List Int)) (b inv x : Int)
    (hb:0≤b ∧ b<30) (h:XorChoicePrefix input costs b inv x)
    (hc:CostAt costs b 1<CostAt costs b 0) :
    XorChoicePrefix input costs (b+1) (inv+CostAt costs b 1)
      (Z.lor x (SimpleC.SL.IntLib.signed_last_nbits (Z.shiftl 1 b) 32)) := by
  have hx:=mask_sum_bounds (fun bit=>CostAt costs bit 1<CostAt costs bit 0) b hb.1
  rw[←h.2.2] at hx
  rw[signed_shift_one b hb,lor_power x b hx hb.1]
  simpa only[min_eq_right (le_of_lt hc),if_pos hc] using choice_step_add input costs b inv x hb.1 h

theorem choice_step_zero (input : List Int) (costs : List (List Int)) (b inv x : Int)
    (hb:0≤b) (h:XorChoicePrefix input costs b inv x)
    (hc:CostAt costs b 0≤CostAt costs b 1) :
    XorChoicePrefix input costs (b+1) (inv+CostAt costs b 0) x := by
  simpa only[min_eq_left hc,if_neg (not_lt_of_ge hc),Int.add_zero] using choice_step_add input costs b inv x hb h

theorem cost_bound_update (costs : List (List Int)) (bit choice delta old_limit new_limit : Int)
    (h:CostBound costs old_limit) (hb:0≤bit ∧ bit<30) (hc:0≤choice ∧ choice<2)
    (hr:Zlength (Znth bit costs [])=2) (hd:0≤delta) (hlimit:old_limit+delta≤new_limit) :
    CostBound (replace_Znth bit (replace_Znth choice (CostAt costs bit choice+delta) (Znth bit costs [])) costs) new_limit := by
  refine ⟨by have ho:=h.1;omega,by rw[Zlength_replace_Znth];exact h.2.1,?_⟩
  intro b c hb' hc'
  rw[cost_value_update costs bit choice delta b c h.2.1 hb hc hr hb' hc']
  have hv:=h.2.2 b c hb' hc'
  split_ifs <;> omega


theorem stable_zero_mid (before : List Int) (scratch : List (Option Int)) (l r bit p zeros : Int)
    (hl:0≤l ∧ l≤r) (hr:r≤Zlength before) (hp:l≤p ∧ p≤r) (hsc:Zlength scratch=Zlength before)
    (hs:StablePartitionPrefix before scratch l r bit r p 0)
    (hz:zeros=SumLib.sum (fun k:Int=>(l≤k ∧ k<r) ∧ BitAt (Znth k before 0) bit=0) (fun _=>1)) :
    p=l+zeros := by
  have hinit:=(hs.resolve_right (by intro h;have he:=h.1;omega)).2
  have hlen:=congrArg Zlength hinit
  rw[slice_length scratch l p (by omega) (by omega),map_length] at hlen
  rw[bit_slice_filter_count before l r bit 0 hl hr] at hz
  omega

theorem stable_one_room (before : List Int) (scratch : List (Option Int)) (l r bit i p : Int)
    (hl:0≤l ∧ l≤i) (hi:i<r) (hr:r≤Zlength before) (hp:l≤p ∧ p≤r) (hsc:Zlength scratch=Zlength before)
    (hs:StablePartitionPrefix before scratch l r bit i p 1) (hb:BitAt (Znth i before 0) bit=1) : p<r := by
  have hinit:=(hs.resolve_left (by intro h;have he:=h.1;omega)).2
  have hlen:=congrArg Zlength hinit
  rw[slice_length scratch l p (by omega) (by omega),map_length,Zlength_app] at hlen
  have hfull:=filter_partition_length (sublist l r before) bit
  rw[Zlength_app,slice_length before l r (by omega) hr] at hfull
  have hsplit:=sublist_split l r (i+1) before (by omega) (by omega)
  have hmore:=congrArg (fun xs=>Zlength (xs.filter (BitIs bit 1))) hsplit
  dsimp only at hmore
  rw[List.filter_append,Zlength_app,slice_snoc 0 before l i hl (by omega),List.filter_append,
    List.filter_cons,BitIs,hb,beq_self_eq_true,if_pos rfl,List.filter_nil,Zlength_app,Zlength_cons,Zlength_nil] at hmore
  have hn:=Zlength_nonneg ((sublist (i+1) r before).filter (BitIs bit 1))
  omega

theorem stable_one_complete (before : List Int) (scratch : List (Option Int)) (l r bit p : Int)
    (hl:0≤l ∧ l≤r) (hr:r≤Zlength before) (hp:l≤p ∧ p≤r) (hsc:Zlength scratch=Zlength before)
    (hs:StablePartitionPrefix before scratch l r bit r p 1) : p=r ∧
      InitializedSlice scratch l r ((sublist l r before).filter (BitIs bit 0)++(sublist l r before).filter (BitIs bit 1)) := by
  have hinit:=(hs.resolve_left (by intro h;have he:=h.1;omega)).2
  have hlen:=congrArg Zlength hinit
  rw[slice_length scratch l p (by omega) (by omega),map_length,filter_partition_length,slice_length before l r hl hr] at hlen
  have he:p=r:=by omega
  exact ⟨he,he ▸ hinit⟩

theorem partition_values_bounds (before partitioned : List Int) (l r : Int)
    (hl:0≤l ∧ l≤r) (hr:r≤Zlength before) (hp:(sublist l r before).Perm partitioned)
    (hb:∀ i,0≤i ∧ i<Zlength before → 0≤Znth i before 0 ∧ Znth i before 0≤1000000000) :
    ∀ i,0≤i ∧ i<Zlength partitioned → 0≤Znth i partitioned 0 ∧ Znth i partitioned 0≤1000000000 := by
  intro i hi
  have hm:=hp.mem_iff.mpr (nth_mem partitioned i hi)
  obtain ⟨j,hj,hjl,he⟩:=member_nth (sublist l r before) _ hm
  rw[slice_length before l r hl hr] at hjl
  rw[Znth_sublist 0 l j r before hl.1 ⟨hj,hjl⟩] at he
  rw[←he]
  apply hb
  omega

theorem replace_values_bounds (values : List Int) (pos value : Int) (hp:0≤pos ∧ pos<Zlength values)
    (hv:0≤value ∧ value≤1000000000)
    (hb:∀ i,0≤i ∧ i<Zlength values → 0≤Znth i values 0 ∧ Znth i values 0≤1000000000) :
    ∀ i,0≤i ∧ i<Zlength values → 0≤Znth i (replace_Znth pos value values) 0 ∧ Znth i (replace_Znth pos value values) 0≤1000000000 := by
  intro i hi
  by_cases he:pos=i
  · subst i;rw[Znth_replace_Znth_Same 0 values pos value hp];exact hv
  · rw[Znth_replace_Znth_Diff 0 values pos i value hp hi he];exact hb i hi

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib
