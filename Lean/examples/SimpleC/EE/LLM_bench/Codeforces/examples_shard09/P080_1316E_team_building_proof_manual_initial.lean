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


open AUXLib SumLib CF09P080 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance initial_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance initial_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance initial_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

private theorem flat_index_bounds {person p j n:Int} (hp:0≤p) (hr:0≤person ∧ person<n) (hj:0≤j ∧ j<p) :
    0≤person*p+j ∧ person*p+j<n*p := by
  constructor <;> nlinarith [mul_nonneg hr.1 hp, mul_nonneg (show 0≤n-person-1 by omega) hp]

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_1
  left
  intro aud skill order_values audience order s n p k dp ndp audience_after order_after __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_after)
  ** (naive_C_Rules.IntArray.full order n order_after)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full_shape dp 128)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
|--
  EX audience_sorted : (List Int), EX order_sorted : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (n = ((@Zlength Int) (aud))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ (((@Zlength Int) (audience_sorted)) = n) ” &&
  “ (((@Zlength Int) (order_sorted)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted order_sorted) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted (0 : Int))) ∧ ((Znth q audience_sorted (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted (0 : Int))) ∧ ((Znth q order_sorted (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full_shape dp 128)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
  have hs:=sorted_state_intro PreH13.symm PreH15 PreH1 PreH2 PreH16 PreH3 PreH4
  have hb:=sorted_audience_bounds PreH13.symm PreH15 PreH1 PreH2 PreH16 PreH3 PreH7
  have ho:∀q:Int,0≤q ∧ q<n → 0≤Znth q order_after 0 ∧ Znth q order_after 0<n:=by
    intro q hq
    exact (permutation_lookup PreH13.symm PreH15 PreH1 PreH2 PreH16 PreH3 hq).1
  have hl:=skill_length __default PreH5 PreH12 PreH13 PreH14
  Exists audience_after order_after
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_2
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full_shape dp 128)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
|--
  EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values : (List Int),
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
  “ ((signed_last_nbits ((Z.shiftl 1 p)) (32)) = (Z.shiftl 1 p)) ” &&
  “ (2 <= (signed_last_nbits ((Z.shiftl 1 p)) (32))) ” &&
  “ ((signed_last_nbits ((Z.shiftl 1 p)) (32)) <= 128) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (signed_last_nbits ((Z.shiftl 1 p)) (32))) ” &&
  “ (((@Zlength Int) (dp_values)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (AllTeamNegInf ((@sublist Int) ((0 : Int)) ((0 : Int)) (dp_values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
  have hb:=full_bounds ⟨PreH3,PreH4⟩
  rw [signed_small _ ⟨by omega,hb.2⟩]
  sep_apply (shape_values dp 128)
  Intros values
  pureIntros
  have hz:AllTeamNegInf (sublist 0 0 values):=by change Forall (fun value => value=TeamNegInf) []; exact Forall.nil
  Exists audience_sorted order_sorted values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_3
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values full_2 m __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full dp 128 ((@replace_Znth Int) (m) ((-(Z.shiftl 1 60))) (dp_values)))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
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
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= full_2) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (AllTeamNegInf ((@sublist Int) ((0 : Int)) ((m + 1)) (dp_values_2))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
  have hp:=allneg_extend dp_values m (by omega) PreH21
  have hl:=Zlength_replace_Znth (l:=dp_values) m (-(Z.shiftl 1 60))
  Exists audience_sorted order_sorted (replace_Znth m (-(Z.shiftl 1 60)) dp_values)
  flat_entailer <;> first | exact hp | assumption | omega

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_4
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values full_2 m __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full dp 128 ((@replace_Znth Int) ((0 : Int)) ((0 : Int)) (dp_values)))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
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
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (Pre k aud skill) ” &&
  “ (SortedPeopleState aud order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud skill order_sorted_2 p k (0 : Int) dp_values_2) ” &&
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
  have hm:m=full_2:=by omega
  have hf:full_2=Z.pow 2 p:=by rw [PreH13,shift_one_pow p (by omega)]
  have hp:=dp_initial (aud:=aud) (skill:=skill) (order:=order_sorted) (by omega : 0≤p) (by omega : 0≤k)
    (by omega : Z.pow 2 p≤m) (by omega : m≤Zlength dp_values) PreH21
  have hb:=initial_bounds (by omega : m≤Zlength dp_values) (by omega : 0<m) PreH21
  rw [hm] at hb
  have hl:=Zlength_replace_Znth (l:=dp_values) 0 0
  Exists audience_sorted order_sorted (replace_Znth 0 0 dp_values)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_6
  left
  intro aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted dp_values full_2 i __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full_shape ndp 128)
|--
  EX aud_input : (List Int), EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values)) = 128) ” &&
  “ (Pre k aud_input skill) ” &&
  “ (SortedPeopleState aud_input order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input skill order_sorted_2 p k i dp_values_2) ” &&
  “ (AllTeamNegInf ((@sublist Int) ((0 : Int)) ((0 : Int)) (ndp_values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
  sep_apply (shape_values ndp 128)
  Intros values
  pureIntros
  have hz:AllTeamNegInf (sublist 0 0 values):=by change Forall (fun value => value=TeamNegInf) []; exact Forall.nil
  Exists aud audience_sorted order_sorted dp_values values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_7
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full ndp 128 ((@replace_Znth Int) (m) ((-(Z.shiftl 1 60))) (ndp_values)))
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (m + 1)) ” &&
  “ ((m + 1) <= full_2) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_2 p k i dp_values_2) ” &&
  “ (AllTeamNegInf ((@sublist Int) ((0 : Int)) ((m + 1)) (ndp_values_2))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q audience_sorted_2 (0 : Int))) ∧ ((Znth q audience_sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> (((0 : Int) <= (Znth q order_sorted_2 (0 : Int))) ∧ ((Znth q order_sorted_2 (0 : Int)) < n))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((Znth q order_values (0 : Int)) = q)) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < (n * p))) -> ((1 <= (Znth idx (List.flatten (skill)) (0 : Int))) ∧ ((Znth idx (List.flatten (skill)) (0 : Int)) <= 1000000000))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < full_2)) -> (((-1152921504606846976) <= (Znth q dp_values_2 (0 : Int))) ∧ ((Znth q dp_values_2 (0 : Int)) <= 100000000000000))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_sorted_2)
  ** (naive_C_Rules.IntArray.full order n order_sorted_2)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values_2)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values_2)
  have hp:=allneg_extend ndp_values m (by omega) PreH26
  have hl:=Zlength_replace_Znth (l:=ndp_values) m (-(Z.shiftl 1 60))
  Exists aud_input audience_sorted order_sorted dp_values (replace_Znth m (-(Z.shiftl 1 60)) ndp_values)
  flat_entailer <;> first | exact hp | assumption | omega

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.solver_entail_wit_8
  left
  intro aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.IntArray.full order n order_sorted)
  ** (naive_C_Rules.Int64Array.full audience n audience_sorted)
  ** (naive_C_Rules.Int64Array.full s (n * p) (List.flatten (skill)))
  ** (naive_C_Rules.Int64Array.full dp 128 dp_values)
  ** (naive_C_Rules.Int64Array.full ndp 128 ndp_values)
|--
  EX aud_input_2 : (List Int), EX audience_sorted_2 : (List Int), EX order_sorted_2 : (List Int), EX dp_values_2 : (List Int), EX ndp_values_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= p) ” &&
  “ (p <= 7) ” &&
  “ (1 <= k) ” &&
  “ (aud_input_2 = aud) ” &&
  “ (n = ((@Zlength Int) (aud_input_2))) ” &&
  “ (p = ((@Zlength Int) ((Znth (0 : Int) skill __default)))) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (order_sorted_2)) = n) ” &&
  “ (((@Zlength Int) ((List.flatten (skill)))) = (n * p)) ” &&
  “ (full_2 = (Z.shiftl 1 p)) ” &&
  “ (2 <= full_2) ” &&
  “ (full_2 <= 128) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((n - 1) - i) = ((n - 1) - i)) ” &&
  “ ((0 : Int) <= ((n - 1) - i)) ” &&
  “ (((n - 1) - i) < n) ” &&
  “ ((Znth ((n - 1) - i) order_sorted (0 : Int)) = (Znth ((n - 1) - i) order_sorted_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth ((n - 1) - i) order_sorted (0 : Int))) ” &&
  “ ((Znth ((n - 1) - i) order_sorted (0 : Int)) < n) ” &&
  “ (((@Zlength Int) (dp_values_2)) = 128) ” &&
  “ (((@Zlength Int) (ndp_values_2)) = 128) ” &&
  “ (Pre k aud_input_2 skill) ” &&
  “ (SortedPeopleState aud_input_2 order_values audience_sorted_2 order_sorted_2) ” &&
  “ (BoundedTeamDPTable aud_input_2 skill order_sorted_2 p k i dp_values_2) ” &&
  “ (BoundedTeamNextRowProgress audience_sorted_2 order_sorted_2 skill p k i dp_values_2 ndp_values_2 (0 : Int)) ” &&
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
  have hm:m=full_2:=by omega
  have hf:full_2=Z.pow 2 p:=by rw [PreH14,shift_one_pow p (by omega)]
  have hn:AllTeamNegInf (sublist 0 (Z.pow 2 p) ndp_values):=by simpa only [hm,hf] using PreH26
  have hp:=next_row_empty (aud:=audience_sorted) (order:=order_sorted) (skill:=skill) (k:=k) (processed:=i)
    dp_values ndp_values (by omega) hn
  have hb:∀q:Int,0≤q ∧ q<full_2 →
      ((-1152921504606846976≤Znth q dp_values 0 ∧ Znth q dp_values 0≤100000000000000) ∧
      -1152921504606846976≤Znth q ndp_values 0) ∧ Znth q ndp_values 0≤100000000000000:=by
    intro q hq
    have hz:=allneg_nth ndp_values m q 0 (by omega) (by omega) PreH26
    refine ⟨⟨PreH31 q hq,?_⟩,?_⟩ <;> rw [hz] <;> decide
  have ho:=PreH28 (n-1-i) ⟨by omega,by omega⟩
  Exists aud_input audience_sorted order_sorted dp_values ndp_values
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
