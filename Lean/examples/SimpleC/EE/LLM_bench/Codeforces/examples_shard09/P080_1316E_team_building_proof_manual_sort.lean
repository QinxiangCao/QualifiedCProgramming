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
local instance sort_SacContext : SacContext := ⟨naive_C_Rules⟩
local instance sort_SacArchContext : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance sort_SacEndianContext : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

private theorem quot_nonnegative (a b : Int) (ha : 0 ≤ a) : Z.quot a b = a / b :=
  Int.tdiv_eq_ediv_of_nonneg ha

private theorem flat_index_bounds {person p j n:Int} (hp:0≤p) (hr:0≤person ∧ person<n) (hj:0≤j ∧ j<p) :
    0≤person*p+j ∧ person*p+j<n*p := by
  constructor <;> nlinarith [mul_nonneg hr.1 hp, mul_nonneg (show 0≤n-person-1 by omega) hp]

theorem proof_of_sort_people_safety_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_safety_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_safety_wit_1
  left
  intro audience_values order_values audience order n PreH1 PreH2 PreH3 PreH4
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "root" ) )) # Int |->_)
  ** ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full audience n audience_values)
  ** (naive_C_Rules.IntArray.full order n order_values)
|--
  “ (((Z.quot n 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n 2) - 1)) ”
  rw [quot_nonnegative _ _ (by omega)]
  flat_entailer <;> (try simp only [INT_MIN,INT_MAX]) <;> omega

theorem proof_of_sort_people_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_1
  left
  intro audience_values order_values audience order n PreH1 PreH2 PreH3 PreH4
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
  “ ((-1) <= ((Z.quot n 2) - 1)) ” &&
  “ (((Z.quot n 2) - 1) <= ((Z.quot n 2) - 1)) ” &&
  “ (PeopleHeapBuildState audience_values order_values audience_now order_now ((Z.quot n 2) - 1) n) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
  rw [quot_nonnegative _ _ (by omega)]
  have hp:PeopleHeapBuildState audience_values order_values audience_values order_values (n/2-1) n:=by
    refine ⟨List.Perm.refl _,?_⟩
    intro child hc hp
    omega
  Exists audience_values order_values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sort_people_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_2
  left
  intro audience_values order_values audience order n audience_now order_now root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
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
  “ (root <= ((Z.quot n 2) - 1)) ” &&
  “ (PeopleHeapBuildState audience_values order_values audience_now_2 order_now_2 root n) ” &&
  “ (PeopleHeapOrderedExceptAt audience_now_2 root (n - 1) root) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  have hp:PeopleHeapOrderedExceptAt audience_now root (n-1) root:=by
    intro child hc hr hne
    exact PreH10.2 child hc (by omega)
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sort_people_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_3
  left
  intro audience_values order_values audience order n audience_now order_now root audience_after order_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_after)
  ** (naive_C_Rules.IntArray.full order n order_after)
|--
  EX audience_now_2 : (List Int), EX order_now_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now_2)) = n) ” &&
  “ (((@Zlength Int) (order_now_2)) = n) ” &&
  “ ((-1) <= (root - 1)) ” &&
  “ ((root - 1) <= ((Z.quot n 2) - 1)) ” &&
  “ (PeopleHeapBuildState audience_values order_values audience_now_2 order_now_2 (root - 1) n) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  have hp:=heap_build_step PreH15 PreH3 PreH4
  Exists audience_after order_after
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sort_people_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_4
  left
  intro audience_values order_values audience order n audience_now order_now root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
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
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) <= (n - 1)) ” &&
  “ (PeopleHeapSortState audience_values order_values audience_now_2 order_now_2 (n - 1)) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  have hr:root = -1:=by omega
  have heap:PeopleHeapParentsFrom audience_now 0 (Zlength audience_now-1):=by
    simpa only [hr,PreH6,neg_add_cancel] using PreH10.2
  have hp:=heap_sort_initial PreH10.1 heap
  rw [PreH6] at hp
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sort_people_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_5
  left
  intro audience_values order_values audience order n audience_now order_now hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full order n ((@replace_Znth Int) (hi) ((Znth (0 : Int) order_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi order_now (0 : Int))) (order_now)))))
  ** ((( &( "q" ) )) # Int |-> ((Znth (0 : Int) order_now (0 : Int))))
  ** (naive_C_Rules.Int64Array.full audience n ((@replace_Znth Int) (hi) ((Znth (0 : Int) audience_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi audience_now (0 : Int))) (audience_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth (0 : Int) audience_now (0 : Int))))
|--
  EX audience_now_2 : (List Int), EX order_now_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now_2)) = n) ” &&
  “ (((@Zlength Int) (order_now_2)) = n) ” &&
  “ (1 <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (PeoplePermutation audience_values order_values audience_now_2 order_now_2) ” &&
  “ (PeopleHeapOrderedExceptAt audience_now_2 (0 : Int) (hi - 1) (0 : Int)) ” &&
  “ (increasing ((@sublist Int) (hi) (n) (audience_now_2))) ” &&
  “ forall (left : Int), forall (right : Int), ((((((0 : Int) <= left) ∧ (left < hi)) ∧ (hi <= right)) ∧ (right < n)) -> ((Znth left audience_now_2 (0 : Int)) <= (Znth right audience_now_2 (0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
  ** ((( &( "q" ) )) # Int |->_)
  have hb:0<hi ∧ hi<Zlength audience_now:=by omega
  have hp:=parallel_swap PreH10.1 (by omega : Zlength audience_now=Zlength order_now)
    (by omega : 0≤(0:Int) ∧ 0<Zlength audience_now) (by omega : 0≤hi ∧ hi<Zlength audience_now)
  have hh:=heap_extract_except hb PreH10.2.1
  have hs:=heap_extract_suffix hb PreH10
  rw [PreH6] at hs
  have hc:∀left right:Int,((0≤left ∧ left<hi) ∧ hi≤right) ∧ right<n →
      Znth left (Swap audience_now 0 hi) 0≤Znth right (Swap audience_now 0 hi) 0:=by
    intro left right h
    exact heap_extract_cross hb PreH10 left right ⟨h.1.1.1,h.1.1.2⟩ ⟨h.1.2,by omega⟩
  have hal:=swap_length audience_now 0 hi
  have hol:=swap_length order_now 0 hi
  sep_apply (naive_C_Rules.store_int_undef_store_int &("q") (Znth 0 order_now 0))
  sep_apply (naive_C_Rules.store_int64_undef_store_int64 &("t") (Znth 0 audience_now 0))
  Exists (Swap audience_now 0 hi) (Swap order_now 0 hi)
  simp only [Swap] at hp hh hs hc hal hol ⊢
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sort_people_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_entail_wit_6
  left
  intro audience_values order_values audience order n audience_now order_now hi audience_after order_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_after)
  ** (naive_C_Rules.IntArray.full order n order_after)
|--
  EX audience_now_2 : (List Int), EX order_now_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (audience_values)) = n) ” &&
  “ (((@Zlength Int) (order_values)) = n) ” &&
  “ (((@Zlength Int) (audience_now_2)) = n) ” &&
  “ (((@Zlength Int) (order_now_2)) = n) ” &&
  “ ((0 : Int) <= (hi - 1)) ” &&
  “ ((hi - 1) <= (n - 1)) ” &&
  “ (PeopleHeapSortState audience_values order_values audience_now_2 order_now_2 (hi - 1)) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_now_2)
  ** (naive_C_Rules.IntArray.full order n order_now_2)
  have hs:sublist hi n audience_after=sublist hi n audience_now:=by simpa only [sub_add_cancel] using PreH5
  have hp:=heap_extract_step PreH11 PreH12 PreH1 PreH2 ⟨PreH13,by omega⟩ PreH15 PreH3 PreH4 hs PreH17
    (fun left right hl hr => PreH18 left right ⟨⟨hl,hr.1⟩,hr.2⟩)
  Exists audience_after order_after
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sort_people_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_return_wit_1
  left
  intro audience_values order_values audience order n audience_now order_now hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  change (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
|--
  EX audience_after : (List Int), EX order_after : (List Int),
  “ (((@Zlength Int) (audience_after)) = n) ” &&
  “ (((@Zlength Int) (order_after)) = n) ” &&
  “ (PeoplePermutation audience_values order_values audience_after order_after) ” &&
  “ (increasing audience_after) ”
  &&  (naive_C_Rules.Int64Array.full audience n audience_after)
  ** (naive_C_Rules.IntArray.full order n order_after)
  have hh:hi=0:=by omega
  have hp:=heap_sort_final (hh ▸ PreH10)
  have hperm:=PreH10.1
  Exists audience_now order_now
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_sort_people_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_goal.sort_people_partial_solve_wit_1_pure
  left
  intro audience_values order_values audience order n audience_now order_now root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have hshift60 : Z.shiftl 1 60=1152921504606846976 := by rfl
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "audience" ) )) # Ptr |-> (audience))
  ** ((( &( "order" ) )) # Ptr |-> (order))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (naive_C_Rules.Int64Array.full audience n audience_now)
  ** (naive_C_Rules.IntArray.full order n order_now)
|--
  “ (root <= (n - 1)) ”
  rw [quot_nonnegative _ _ (by omega)] at PreH8
  flat_entailer <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_proof_manual
