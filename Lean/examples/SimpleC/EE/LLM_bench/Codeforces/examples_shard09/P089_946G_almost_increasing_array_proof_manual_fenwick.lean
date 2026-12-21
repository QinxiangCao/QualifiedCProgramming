import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_initial
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_compression
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_auto

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]



set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option Elab.async false
open AUXLib CF09P089 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance cf09p089Context : SacContext := ⟨naive_C_Rules⟩
local instance cf09p089Arch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf09p089Endian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_upd_safety_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_safety_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_safety_wit_1
  left
  intro total bit_l m bit nvals i v bit_cur i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit total ((@replace_Znth Int) (i_2) (v) (bit_cur)))
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i_2))
|--
  “ ((i_2 + (Z.land i_2 (-i_2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + (Z.land i_2 (-i_2)))) ”
  have hb := lowbit_bounds (show 0 < i_2 by omega)
  unfold MaxBitLowbit at hb
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_upd_safety_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_safety_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_safety_wit_3
  left
  intro total bit_l m bit nvals i v bit_cur i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit total bit_cur)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "i" ) )) # Int |-> (i_2))
|--
  “ ((i_2 + (Z.land i_2 (-i_2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 + (Z.land i_2 (-i_2)))) ”
  have hb := lowbit_bounds (show 0 < i_2 by omega)
  unfold MaxBitLowbit at hb
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_upd_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_entail_wit_1
  left
  intro total bit_l m bit nvals i v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  change (naive_C_Rules.IntArray.full bit total bit_l)
|--
  EX bit_cur : (List Int),
  “ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ (1 <= i) ” &&
  “ (i <= nvals) ” &&
  “ ((-1000000000) <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (i <= i) ” &&
  “ (i <= (2 * nvals)) ” &&
  “ (((@Zlength Int) (bit_cur)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_cur (0 : Int))) ∧ ((Znth k bit_cur (0 : Int)) <= 1000000000))) ” &&
  “ (MaxBitRep m bit_l nvals) ” &&
  “ (MaxBitAddProgress bit_l bit_cur nvals i i v) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_cur)
  have hp := progress_initial (entry:=bit_l) (n:=nvals) (v:=v) PreH4
  Exists bit_l
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_upd_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_entail_wit_2_1
  left
  intro total bit_l m bit nvals i v bit_cur i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full bit total ((@replace_Znth Int) (i_2) (v) (bit_cur)))
|--
  EX bit_cur_2 : (List Int),
  “ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ (1 <= i) ” &&
  “ (i <= nvals) ” &&
  “ ((-1000000000) <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (i <= (i_2 + (Z.land i_2 (-i_2)))) ” &&
  “ ((i_2 + (Z.land i_2 (-i_2))) <= (2 * nvals)) ” &&
  “ (((@Zlength Int) (bit_cur_2)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_cur_2 (0 : Int))) ∧ ((Znth k bit_cur_2 (0 : Int)) <= 1000000000))) ” &&
  “ (MaxBitRep m bit_l nvals) ” &&
  “ (MaxBitAddProgress bit_l bit_cur_2 nvals i (i_2 + (Z.land i_2 (-i_2))) v) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_cur_2)
  have hb := lowbit_bounds (show 0 < i_2 by omega)
  unfold MaxBitLowbit at hb
  have hp := progress_write (show 1 ≤ i_2 ∧ i_2 ≤ nvals by omega) (show 1 ≤ i ∧ i ≤ i_2 by omega) (show nvals < Zlength bit_cur by omega) PreH15
  rw [max_eq_right (by omega : Znth i_2 bit_cur 0 ≤ v)] at hp
  have hl := Zlength_replace_Znth (l:=bit_cur) i_2 v
  have hr := replace_bounds (xs:=bit_cur) (q:=i_2) (v:=v) (lo:= -1000000000) (hi:=1000000000) (fun q hq => PreH13 q (by omega)) (by omega) (by omega)
  have hr' : ∀ q, 0 ≤ q ∧ q < total → -1000000000 ≤ Znth q (replace_Znth i_2 v bit_cur) 0 ∧ Znth q (replace_Znth i_2 v bit_cur) 0 ≤ 1000000000 := fun q hq => hr q (by omega)
  Exists (replace_Znth i_2 v bit_cur)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_upd_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_entail_wit_2_2
  left
  intro total bit_l m bit nvals i v bit_cur i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full bit total bit_cur)
|--
  EX bit_cur_2 : (List Int),
  “ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ (1 <= i) ” &&
  “ (i <= nvals) ” &&
  “ ((-1000000000) <= v) ” &&
  “ (v <= 1000000000) ” &&
  “ (i <= (i_2 + (Z.land i_2 (-i_2)))) ” &&
  “ ((i_2 + (Z.land i_2 (-i_2))) <= (2 * nvals)) ” &&
  “ (((@Zlength Int) (bit_cur_2)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_cur_2 (0 : Int))) ∧ ((Znth k bit_cur_2 (0 : Int)) <= 1000000000))) ” &&
  “ (MaxBitRep m bit_l nvals) ” &&
  “ (MaxBitAddProgress bit_l bit_cur_2 nvals i (i_2 + (Z.land i_2 (-i_2))) v) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_cur_2)
  have hb := lowbit_bounds (show 0 < i_2 by omega)
  unfold MaxBitLowbit at hb
  have hp := progress_skip (show 1 ≤ i_2 ∧ i_2 ≤ nvals by omega) (show 1 ≤ i ∧ i ≤ i_2 by omega) PreH15 PreH1
  Exists bit_cur
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_upd_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.upd_return_wit_1
  left
  intro total bit_l m bit nvals i v bit_cur i_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full bit total bit_cur)
|--
  EX bit_l1 : (List Int),
  “ (((@Zlength Int) (bit_l1)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000))) ” &&
  “ (MaxBitRep (MaxBitInsert (m) (i) (v)) bit_l1 nvals) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_l1)
  have hp := rep_of_progress ⟨PreH5,PreH6⟩ PreH1 PreH13 PreH14
  Exists bit_cur
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_qry_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_safety_wit_4
  left
  intro total nvals bit_l m bit i i_2 r PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit total bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "r" ) )) # Int |-> ((Znth i_2 bit_l (0 : Int))))
|--
  “ ((i_2 - (Z.land i_2 (-i_2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 - (Z.land i_2 (-i_2)))) ”
  have hb := lowbit_bounds (show 0 < i_2 by omega)
  unfold MaxBitLowbit at hb
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_qry_safety_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_safety_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_safety_wit_6
  left
  intro total nvals bit_l m bit i i_2 r PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit total bit_l)
  ** ((( &( "bit" ) )) # Ptr |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "r" ) )) # Int |-> (r))
|--
  “ ((i_2 - (Z.land i_2 (-i_2))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i_2 - (Z.land i_2 (-i_2)))) ”
  have hb := lowbit_bounds (show 0 < i_2 by omega)
  unfold MaxBitLowbit at hb
  simp only [INT_MIN,INT_MAX]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_qry_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_entail_wit_1
  left
  intro total nvals bit_l m bit i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change (naive_C_Rules.IntArray.full bit total bit_l)
|--
  “ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= nvals) ” &&
  “ (((@Zlength Int) (bit_l)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_l (0 : Int))) ∧ ((Znth k bit_l (0 : Int)) <= 1000000000))) ” &&
  “ ((-1000000000) <= (-1000000000)) ” &&
  “ ((-1000000000) <= 1000000000) ” &&
  “ (MaxBitRep m bit_l nvals) ” &&
  “ (MaxBitQueryState m i i (-1000000000)) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_l)
  have hp := query_initial m i
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_qry_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_entail_wit_2_1
  left
  intro total nvals bit_l m bit i i_2 r PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full bit total bit_l)
|--
  “ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ ((0 : Int) <= (i_2 - (Z.land i_2 (-i_2)))) ” &&
  “ ((i_2 - (Z.land i_2 (-i_2))) <= i) ” &&
  “ (i <= nvals) ” &&
  “ (((@Zlength Int) (bit_l)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_l (0 : Int))) ∧ ((Znth k bit_l (0 : Int)) <= 1000000000))) ” &&
  “ ((-1000000000) <= (Znth i_2 bit_l (0 : Int))) ” &&
  “ ((Znth i_2 bit_l (0 : Int)) <= 1000000000) ” &&
  “ (MaxBitRep m bit_l nvals) ” &&
  “ (MaxBitQueryState m i (i_2 - (Z.land i_2 (-i_2))) (Znth i_2 bit_l (0 : Int))) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_l)
  have hb := lowbit_bounds PreH2
  unfold MaxBitLowbit at hb
  have hp := query_step (show 1 ≤ i_2 ∧ i_2 ≤ i by omega) PreH8 PreH13 PreH14
  have hr := PreH10 i_2 (by omega)
  rw [max_eq_right (by omega : r ≤ Znth i_2 bit_l 0)] at hp
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_qry_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_entail_wit_2_2
  left
  intro total nvals bit_l m bit i i_2 r PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full bit total bit_l)
|--
  “ (1 <= nvals) ” &&
  “ ((nvals + 1) <= total) ” &&
  “ (total <= 400001) ” &&
  “ ((0 : Int) <= (i_2 - (Z.land i_2 (-i_2)))) ” &&
  “ ((i_2 - (Z.land i_2 (-i_2))) <= i) ” &&
  “ (i <= nvals) ” &&
  “ (((@Zlength Int) (bit_l)) = total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-1000000000) <= (Znth k bit_l (0 : Int))) ∧ ((Znth k bit_l (0 : Int)) <= 1000000000))) ” &&
  “ ((-1000000000) <= r) ” &&
  “ (r <= 1000000000) ” &&
  “ (MaxBitRep m bit_l nvals) ” &&
  “ (MaxBitQueryState m i (i_2 - (Z.land i_2 (-i_2))) r) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_l)
  have hb := lowbit_bounds PreH2
  unfold MaxBitLowbit at hb
  have hp := query_step (show 1 ≤ i_2 ∧ i_2 ≤ i by omega) PreH8 PreH13 PreH14
  have hr := PreH10 i_2 (by omega)
  rw [max_eq_left PreH1] at hp
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_qry_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.qry_return_wit_1
  left
  intro total nvals bit_l m bit i i_2 r PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.IntArray.full bit total bit_l)
|--
  “ (r = (RangeMax (m) (1) ((i + 1)))) ” &&
  “ ((-1000000000) <= r) ” &&
  “ (r <= 1000000000) ”
  &&  (naive_C_Rules.IntArray.full bit total bit_l)
  have he : i_2=0 := by omega
  have hp : r=RangeMax m 1 (i+1) := by simpa only [he,MaxBitQueryState,zero_add] using PreH13
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_rank_of_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_1
  left
  intro total vals_l v vals nvals PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
  change (naive_C_Rules.IntArray.full vals total vals_l)
|--
  “ (1 <= nvals) ” &&
  “ (nvals <= total) ” &&
  “ (total <= 400000) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ ((-2000000000) <= v) ” &&
  “ (v <= 2000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-2000000000) <= (Znth k vals_l (0 : Int))) ∧ ((Znth k vals_l (0 : Int)) <= 2000000000))) ” &&
  “ (StrictIncPrefix vals_l nvals) ” &&
  “ (MemberPrefix vals_l nvals v) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (nvals - 1)) ” &&
  “ ((nvals - 1) <= (nvals - 1)) ” &&
  “ (RankSearchState vals_l v (0 : Int) (nvals - 1)) ”
  &&  (naive_C_Rules.IntArray.full vals total vals_l)
  have hs : RankSearchState vals_l v 0 (nvals-1) := by
    refine ⟨fun q hq => by omega,?_⟩
    obtain ⟨q,hq,he⟩ := PreH8
    by_cases hlast : q=nvals-1
    · rw [←hlast,he]
    · have hh := PreH7 q (nvals-1) hq.1 (by omega) (by omega)
      omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_rank_of_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_2
  left
  intro total vals_l v vals nvals lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full vals total vals_l)
|--
  “ (1 <= nvals) ” &&
  “ (nvals <= total) ” &&
  “ (total <= 400000) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ ((-2000000000) <= v) ” &&
  “ (v <= 2000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-2000000000) <= (Znth k vals_l (0 : Int))) ∧ ((Znth k vals_l (0 : Int)) <= 2000000000))) ” &&
  “ (StrictIncPrefix vals_l nvals) ” &&
  “ (MemberPrefix vals_l nvals v) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < hi) ” &&
  “ (hi <= (nvals - 1)) ” &&
  “ (RankSearchState vals_l v lo hi) ”
  &&  (naive_C_Rules.IntArray.full vals total vals_l)
  have hdiv : Z.quot (lo+hi) 2=(lo+hi)/2 := by
    unfold Z.quot
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hb : lo ≤ Z.quot (lo+hi) 2 ∧ Z.quot (lo+hi) 2 < hi := by rw [hdiv]; omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_rank_of_entail_wit_3_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_3_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_3_1
  left
  intro total vals_l v vals nvals lo mid hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full vals total vals_l)
|--
  “ (1 <= nvals) ” &&
  “ (nvals <= total) ” &&
  “ (total <= 400000) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ ((-2000000000) <= v) ” &&
  “ (v <= 2000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-2000000000) <= (Znth k vals_l (0 : Int))) ∧ ((Znth k vals_l (0 : Int)) <= 2000000000))) ” &&
  “ (StrictIncPrefix vals_l nvals) ” &&
  “ (MemberPrefix vals_l nvals v) ” &&
  “ ((0 : Int) <= (mid + 1)) ” &&
  “ ((mid + 1) <= hi) ” &&
  “ (hi <= (nvals - 1)) ” &&
  “ (RankSearchState vals_l v (mid + 1) hi) ”
  &&  (naive_C_Rules.IntArray.full vals total vals_l)
  have hs : RankSearchState vals_l v (mid+1) hi := by
    refine ⟨?_,PreH15.2⟩
    intro q hq
    by_cases he : q=mid
    · rw [he]; exact PreH1
    · have hh := PreH9 q mid hq.1 (by omega) (by omega)
      omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_rank_of_entail_wit_3_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_3_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_entail_wit_3_2
  left
  intro total vals_l v vals nvals lo mid hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.IntArray.full vals total vals_l)
|--
  “ (1 <= nvals) ” &&
  “ (nvals <= total) ” &&
  “ (total <= 400000) ” &&
  “ (((@Zlength Int) (vals_l)) = total) ” &&
  “ ((-2000000000) <= v) ” &&
  “ (v <= 2000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < total)) -> (((-2000000000) <= (Znth k vals_l (0 : Int))) ∧ ((Znth k vals_l (0 : Int)) <= 2000000000))) ” &&
  “ (StrictIncPrefix vals_l nvals) ” &&
  “ (MemberPrefix vals_l nvals v) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= mid) ” &&
  “ (mid <= (nvals - 1)) ” &&
  “ (RankSearchState vals_l v lo mid) ”
  &&  (naive_C_Rules.IntArray.full vals total vals_l)
  have hs : RankSearchState vals_l v lo mid := ⟨PreH15.1,PreH1⟩
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_rank_of_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.rank_of_return_wit_1
  left
  intro total vals_l v vals nvals lo hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full vals total vals_l)
|--
  “ (RankResult vals_l nvals v (lo + 1)) ” &&
  “ (1 <= (lo + 1)) ” &&
  “ ((lo + 1) <= nvals) ”
  &&  (naive_C_Rules.IntArray.full vals total vals_l)
  have he : hi=lo := by omega
  have hs : RankSearchState vals_l v lo lo := he ▸ PreH14
  have hv := rank_pin PreH9 PreH10 hs (by omega)
  have hr : RankResult vals_l nvals v (lo+1) := by
    refine ⟨by omega,?_,?_⟩
    · simpa only [add_sub_cancel_right] using hv
    · simpa only [add_sub_cancel_right] using PreH14.1
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual
