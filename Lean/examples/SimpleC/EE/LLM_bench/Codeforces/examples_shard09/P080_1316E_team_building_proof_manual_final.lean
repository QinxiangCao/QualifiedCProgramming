import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_value_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_storage
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_correct
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_safety
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_heap_frame
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_role_init
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_role_step
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_auto

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]



open AUXLib SumLib CF09P080 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance final_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance final_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance final_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

private theorem flat_index_bounds {person p j n:Int} (hp:0≤p) (hr:0≤person ∧ person<n) (hj:0≤j ∧ j<p) :
    0≤person*p+j ∧ person*p+j<n*p := by
  constructor <;> nlinarith [mul_nonneg hr.1 hp, mul_nonneg (show 0≤n-person-1 by omega) hp]

theorem proof_of_solver_entail_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_17 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_17
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
|--
  EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (n = ((@Zlength Int) (aud))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud skill order_sorted_2 p k (i + 1) ndp_values_2) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_2)
  have hm:m=Z.pow 2 p:=by rw [shift_one_pow p (by omega)] at PreH14; omega
  rw [hm] at PreH32
  have hp:=complete_row __default (by omega) PreH8 PreH9 PreH29 ⟨by omega,PreH5⟩ PreH6
    ⟨PreH17,PreH18⟩ PreH11 PreH12 PreH10 PreH35 PreH30 PreH33 PreH36 PreH31 PreH32
  subst aud_input
  Exists audience_sorted order_sorted dp_values ndp_values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_18 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_18
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values ndp_values full_2 i rank person __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
|--
  EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (n = ((@Zlength Int) (aud))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud skill order_sorted_2 p k (i + 1) ndp_values_2) ” &&
  “ (BoundedTeamCopyPrefix ndp_values_2 dp_values_2 (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_2)
  have hp:BoundedTeamCopyPrefix ndp_values dp_values 0:=by intro q hq; omega
  Exists audience_sorted order_sorted dp_values ndp_values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_19 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_19
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values ndp_values full_2 i m rank person __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full dp 128 ((@replace_Znth Int) (m) ((Znth m ndp_values (0 : Int))) (dp_values)))
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
|--
  EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= full_2) ” &&
  “ (rank = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= rank) ” &&
  “ (rank < n) ” &&
  “ (person = (Znth rank order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= person) ” &&
  “ (person < n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (n = ((@Zlength Int) (aud))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud skill order_sorted_2 p k (i + 1) ndp_values_2) ” &&
  “ (BoundedTeamCopyPrefix ndp_values_2 dp_values_2 (m + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000)) ∧ ((-1152921504606846976) <= (Znth q ndp_values_2 (0 : Int)))) ∧ ((Znth q ndp_values_2 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_2)
  have he:Znth m ndp_values 0=Znth m ndp_values TeamNegInf:=Znth_indep _ _ _ _ (by omega)
  have hp:=copy_prefix_step (by omega : 0≤m ∧ m<Zlength dp_values) PreH31
  rw [←he] at hp
  have hl:=Zlength_replace_Znth (l:=dp_values) m (Znth m ndp_values 0)
  have hb1:=replace_bounds (by omega : full_2≤Zlength dp_values) ⟨PreH12,PreH1⟩
    ⟨(PreH36 m ⟨PreH12,PreH1⟩).1.2,(PreH36 m ⟨PreH12,PreH1⟩).2⟩
    (fun q hq => (PreH36 q hq).1.1)
  have hb:∀q:Int,0≤q ∧ q<full_2 →
      ((-1152921504606846976≤Znth q (replace_Znth m (Znth m ndp_values 0) dp_values) 0 ∧
        Znth q (replace_Znth m (Znth m ndp_values 0) dp_values) 0≤100000000000000) ∧
        -1152921504606846976≤Znth q ndp_values 0) ∧ Znth q ndp_values 0≤100000000000000:=by
    intro q hq
    exact ⟨⟨hb1 q hq,(PreH36 q hq).1.2⟩,(PreH36 q hq).2⟩
  Exists audience_sorted order_sorted (replace_Znth m (Znth m ndp_values 0) dp_values) ndp_values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_20 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_20 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_20
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values ndp_values full_2 i m rank person __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
|--
  EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (n = ((@Zlength Int) (aud))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud skill order_sorted_2 p k (i + 1) dp_values_2) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
  have hf:full_2=Z.pow 2 p:=by rw [PreH7,shift_one_pow p (by omega)]
  have hp:=copy_table (by omega : Z.pow 2 p≤m) PreH31 PreH30
  have hb:=fun q hq => (PreH36 q hq).1.1
  generalize hcap : (128 : Int) = cap at *
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape ndp cap ndp_values)
  Exists audience_sorted order_sorted dp_values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_21 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_21 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_21
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values full_2 i __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
|--
  EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values : (List Int),
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud skill order_sorted_2 p k n dp_values_2) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ (Spec k aud skill (Znth (full_2 - 1) dp_values_2 (0 : Int))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
  have hi:i=n:=by omega
  rw [hi] at PreH21
  have hf:full_2=Z.pow 2 p:=by rw [PreH13,shift_one_pow p (by omega)]
  have hp:=final_result __default (by omega) PreH7 PreH8 PreH19 (by omega) (by omega)
    (by omega : Z.pow 2 p≤Zlength dp_values) PreH10 PreH11 PreH9 PreH24 PreH20 PreH21
  rw [←hf] at hp
  generalize hcap : (128 : Int) = cap at *
  sep_apply (shape_values ndp cap)
  Intros values
  pureIntros
  Exists audience_sorted order_sorted dp_values values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_return_wit_1
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values ndp_values full_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
|--
  EX aud_after : (List Int), EX order_after : (List Int),
  “ (Spec k aud skill (Znth (full_2 - 1) dp_values (0 : Int))) ” &&
  “ (((@Zlength Int) (aud_after)) = n) ” &&
  “ (((@Zlength Int) (order_after)) = n) ”
  &&  (naive_C_Rules.Int64Array.full audience n aud_after)
  ** (naive_C_Rules.IntArray.full order n order_after)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full_shape dp 128)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
  generalize hcap : (128 : Int) = cap at *
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape dp cap dp_values)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape ndp cap ndp_values)
  Exists audience_sorted order_sorted
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
