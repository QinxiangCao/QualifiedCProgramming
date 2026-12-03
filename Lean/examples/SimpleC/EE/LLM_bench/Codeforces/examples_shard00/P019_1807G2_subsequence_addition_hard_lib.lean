import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import AUXLib.ListLib.Arithmetic
import SumLib.ZRange
import SetsClass.RelsDomain
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_lib
open AUXLib
noncomputable def OneSubsequenceAddition (before after : List Int) : Prop :=
  ∃ (chosen : Int → Prop) (pref suffix : List Int), 0 < Zlength before ∧
    (∃ i, (0 ≤ i ∧ i < Zlength before) ∧ chosen i) ∧ before=pref++suffix ∧
    after=pref++[SumLib.sum (fun i : Int => (0 ≤ i ∧ i < Zlength before) ∧ chosen i) (fun i => Znth i before 0)]++suffix
def Pre (final : List Int) : Prop := (1 ≤ Zlength final ∧ Zlength final ≤ 200000) ∧ Forall (fun x => 1 ≤ x ∧ x ≤ 200000) final
noncomputable def Spec (final : List Int) (out : Int) : Prop :=
  (out=0 ∨ out=1) ∧ (out=1 ↔ clos_refl_trans OneSubsequenceAddition [1] final)
def SortedAcceptance (sorted : List Int) : Prop :=
  0 < Zlength sorted ∧ Znth 0 sorted 0=1 ∧ ∀ i, 1 ≤ i ∧ i < Zlength sorted → Znth i sorted 0 ≤ AUXLib.sum (sublist 0 i sorted)
def PrefixAdditionState (sorted : List Int) (processed total : Int) : Prop :=
  (1 ≤ processed ∧ processed ≤ Zlength sorted) ∧ total=AUXLib.sum (sublist 0 processed sorted) ∧ Znth 0 sorted 0=1 ∧
  ∀ i, 1 ≤ i ∧ i < processed → Znth i sorted 0 ≤ AUXLib.sum (sublist 0 i sorted)
noncomputable def FullDecisionSpecBridge (original sorted : List Int) : Prop :=
  ∀ out, Spec original out ↔ (out=0 ∨ out=1) ∧ (out=1 ↔ SortedAcceptance sorted)

theorem sorted_index_bounds_from_permutation__prefix_state (input sorted : List Int) (lo hi : Int)
    (hb : ∀ i, 0 ≤ i ∧ i < Zlength input → lo ≤ Znth i input 0 ∧ Znth i input 0 ≤ hi)
    (hp : input.Perm sorted) : ∀ i, 0 ≤ i ∧ i < Zlength sorted → lo ≤ Znth i sorted 0 ∧ Znth i sorted 0 ≤ hi := by
  apply (Forall_Znth (fun x => lo ≤ x ∧ x ≤ hi) 0 sorted).mp
  have hf := (Forall_Znth (fun x => lo ≤ x ∧ x ≤ hi) 0 input).mpr hb
  apply Forall.iff_forall_mem.mpr
  intro x hx
  exact (Forall.iff_forall_mem.mp hf) x ((hp.mem_iff).mpr hx)

theorem sum_sublist_succ__prefix_state (xs : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength xs) :
    AUXLib.sum (sublist 0 (i+1) xs) = AUXLib.sum (sublist 0 i xs) + Znth i xs 0 := by
  rw [sublist_split 0 (i+1) i xs (by omega) (by omega),sublist_single 0 i xs hi,AUXLib.sum_app]
  simp only [AUXLib.sum,List.foldr_cons,List.foldr_nil,Int.add_zero]

theorem prefix_state_at_end_sorted_acceptance__decision_results (sorted : List Int) (processed total : Int)
    (he : Zlength sorted ≤ processed) (hs : PrefixAdditionState sorted processed total) : SortedAcceptance sorted := by
  rcases hs with ⟨⟨hl,hu⟩,ht,hh,hp⟩
  exact ⟨by omega,hh,fun i hi => hp i (by omega)⟩

theorem prefix_state_violation_not_sorted_acceptance__decision_results (sorted : List Int) (processed total : Int)
    (he : processed < Zlength sorted) (hs : PrefixAdditionState sorted processed total)
    (hv : Znth processed sorted 0 > total) : ¬SortedAcceptance sorted := by
  rintro ⟨hl,hh,ha⟩
  rcases hs with ⟨⟨hlo,hhi⟩,ht,_,_⟩
  have hb := ha processed ⟨hlo,he⟩
  omega
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_lib
