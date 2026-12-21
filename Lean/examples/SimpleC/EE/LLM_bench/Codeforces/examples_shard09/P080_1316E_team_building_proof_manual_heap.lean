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
local instance heap_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance heap_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance heap_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

private theorem flat_index_bounds {person p j n:Int} (hp:0≤p) (hr:0≤person ∧ person<n) (hj:0≤j ∧ j<p) :
    0≤person*p+j ∧ person*p+j<n*p := by
  constructor <;> nlinarith [mul_nonneg hr.1 hp, mul_nonneg (show 0≤n-person-1 by omega) hp]

theorem proof_of_popcount_safety_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_safety_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_safety_wit_2
  left
  intro v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "v" ) )) # UInt |-> (v_2))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((c + (Z.land v_2 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + (Z.land v_2 1))) ”
  rw [and_one]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_popcount_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_entail_wit_1
  left
  intro v PreH1 PreH2
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v < 128) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v < 128) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 7) ” &&
  “ (BitCountProgress v v (0 : Int)) ”
  &&  emp
  have hp:=popcount_initial v
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_popcount_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_entail_wit_2
  left
  intro v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change TT && emp 
|--
  “ ((0 : Int) <= v) ” &&
  “ (v < 128) ” &&
  “ ((0 : Int) <= (Z.shiftr v_2 1)) ” &&
  “ ((Z.shiftr v_2 1) < 128) ” &&
  “ ((0 : Int) <= (c + (Z.land v_2 1))) ” &&
  “ ((c + (Z.land v_2 1)) <= 7) ” &&
  “ (BitCountProgress v (Z.shiftr v_2 1) (c + (Z.land v_2 1))) ”
  &&  emp
  have hp:=popcount_step ⟨PreH1,PreH2⟩ PreH8 PreH7
  have hb:=popcount_step_bound ⟨PreH1,PreH2⟩ PreH8 PreH7
  have hr:=shift_remaining_bounds ⟨PreH3,PreH4⟩
  have ha:0≤Z.land v_2 1:=by rw [and_one]; omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_popcount_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.popcount_return_wit_1
  left
  intro v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change TT && emp 
|--
  “ (BitCount v c) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= 7) ”
  &&  emp
  have hp:=popcount_finish ⟨PreH1,PreH2⟩ PreH8 PreH7
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sift_people_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_1
  left
  intro audience_values order_values n audience order root hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_values)
  ** (naive_C_Rules.IntArray.full order n order_values)
|--
  EX audience_now : (List Int), EX order_now : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now)) = n) ” &&
  “ (((@Zlength Int) (order_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (PeopleSiftProgress audience_values order_values audience_now order_now root root hi n) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
  have hp:PeopleSiftProgress audience_values order_values audience_values order_values root root hi n:=
    ⟨List.Perm.refl _,rfl,rfl,PreH8,Or.inl rfl⟩
  Exists audience_values order_values
  flat_entailer <;> (try simp only [INT_MAX]) <;> first | assumption | exact True.intro | omega

theorem proof_of_sift_people_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_2_1
  left
  intro audience_values order_values n audience order root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
|--
  EX audience_now_2 : (List Int), EX order_now_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now_2)) = n) ” &&
  “ (((@Zlength Int) (order_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= hi) ” &&
  “ (PeopleSiftProgress audience_values order_values audience_now_2 order_now_2 root root_2 hi n) ” &&
  “ (PeopleSelectedLargerChild audience_now_2 root_2 hi (((2 * root_2) + 1) + 1)) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  have hc:PeopleSelectedLargerChild audience_now root_2 hi (2*root_2+1+1):=by
    refine ⟨Or.inr (by omega),PreH2,?_,?_⟩ <;> intro h <;> (try rw [show 2*root_2+2=2*root_2+1+1 by omega]) <;> omega
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sift_people_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_2_2
  left
  intro audience_values order_values n audience order root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
|--
  EX audience_now_2 : (List Int), EX order_now_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now_2)) = n) ” &&
  “ (((@Zlength Int) (order_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (PeopleSiftProgress audience_values order_values audience_now_2 order_now_2 root root_2 hi n) ” &&
  “ (PeopleSelectedLargerChild audience_now_2 root_2 hi ((2 * root_2) + 1)) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  have hc:PeopleSelectedLargerChild audience_now root_2 hi (2*root_2+1):=by
    refine ⟨Or.inl rfl,PreH2,?_,?_⟩ <;> intro h <;> omega
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sift_people_entail_wit_2_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_2_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_2_3
  left
  intro audience_values order_values n audience order root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
|--
  EX audience_now_2 : (List Int), EX order_now_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now_2)) = n) ” &&
  “ (((@Zlength Int) (order_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (PeopleSiftProgress audience_values order_values audience_now_2 order_now_2 root root_2 hi n) ” &&
  “ (PeopleSelectedLargerChild audience_now_2 root_2 hi ((2 * root_2) + 1)) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  have hc:PeopleSelectedLargerChild audience_now root_2 hi (2*root_2+1):=by
    refine ⟨Or.inl rfl,PreH3,?_,?_⟩ <;> intro h <;> (try rw [show 2*root_2+2=2*root_2+1+1 by omega]) <;> omega
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sift_people_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_entail_wit_3
  left
  intro audience_values order_values n audience order root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full order n ((@replace_Znth Int) (child) ((Znth root_2 order_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child order_now (0 : Int))) (order_now)))))
  ** ((( &( "q" ) )) # Int |-> ((Znth root_2 order_now (0 : Int))))
  ** (naive_C_Rules.Int64Array.full audience n ((@replace_Znth Int) (child) ((Znth root_2 audience_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child audience_now (0 : Int))) (audience_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth root_2 audience_now (0 : Int))))
|--
  EX audience_now_2 : (List Int), EX order_now_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now_2)) = n) ” &&
  “ (((@Zlength Int) (order_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 < child) ” &&
  “ (child <= hi) ” &&
  “ (hi < n) ” &&
  “ (PeopleSiftProgress audience_values order_values audience_now_2 order_now_2 root child hi n) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
  ** ((( &( "q" ) )) # Int |->_)
  have hp:=sift_swap_progress PreH6 PreH7 ⟨PreH8,PreH9⟩ PreH10 PreH11 PreH1 PreH14 PreH15
  have hc:root_2<child:=by rcases PreH15.1 with h | h <;> omega
  sep_apply (naive_C_Rules.store_int_undef_store_int &("q") (Znth root_2 order_now 0))
  sep_apply (naive_C_Rules.store_int64_undef_store_int64 &("t") (Znth root_2 audience_now 0))
  Exists (Swap audience_now root_2 child) (Swap order_now root_2 child)
  have hal:=swap_length audience_now root_2 child
  have hol:=swap_length order_now root_2 child
  simp only [Swap] at hp hal hol ⊢
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sift_people_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_return_wit_1
  left
  intro audience_values order_values n audience order root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
|--
  EX audience_after : (List Int), EX order_after : (List Int),
  “ (((@Zlength Int) (audience_after)) = n) ” &&
  “ (((@Zlength Int) (order_after)) = n) ” &&
  “ (PeoplePermutation audience_values order_values audience_after order_after) ” &&
  “ (PeopleHeapParentsFrom audience_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (audience_after)) = ((@sublist Int) ((hi + 1)) (n) (audience_values))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (order_after)) = ((@sublist Int) ((hi + 1)) (n) (order_values))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_after)
  ** (naive_C_Rules.IntArray.full order n order_after)
  have hp:=sift_exit ⟨PreH8,PreH9⟩ PreH14 (Or.inr ⟨child,PreH15,PreH1⟩)
  rcases PreH14 with ⟨hperm,hs1,hs2,hrest⟩
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sift_people_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sift_people_return_wit_2
  left
  intro audience_values order_values n audience order root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
|--
  EX audience_after : (List Int), EX order_after : (List Int),
  “ (((@Zlength Int) (audience_after)) = n) ” &&
  “ (((@Zlength Int) (order_after)) = n) ” &&
  “ (PeoplePermutation audience_values order_values audience_after order_after) ” &&
  “ (PeopleHeapParentsFrom audience_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (audience_after)) = ((@sublist Int) ((hi + 1)) (n) (audience_values))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (order_after)) = ((@sublist Int) ((hi + 1)) (n) (order_values))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_after)
  ** (naive_C_Rules.IntArray.full order n order_after)
  have hp:=sift_exit ⟨PreH8,PreH9⟩ PreH14 (Or.inl PreH1)
  rcases PreH14 with ⟨hperm,hs1,hs2,hrest⟩
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
