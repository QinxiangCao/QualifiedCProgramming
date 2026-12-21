import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_edges
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_joint_advance
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]



set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option Elab.async false
open AUXLib CF00P089 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance cf00p089block_closeContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089block_closeArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089block_closeEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_13_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_2
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hp := canonical_close_leading PreH22 (show l ≤ i by omega) PreH1
  have hj := joint_advance PreH23 (show l ≤ i by omega) (canonical_projects hp)
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  Exists blocks i
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_13_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_3
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hp := canonical_close_leading PreH22 (show l ≤ i by omega) PreH1
  have hj := joint_advance PreH23 (show l ≤ i by omega) (canonical_projects hp)
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  Exists blocks i
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_13_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_4
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have he : i=n := by omega
  have hp0 := canonical_close_trailing PreH21 (show l ≤ i by omega) (show Zlength values ≤ i by omega)
  have hj0 := joint_advance PreH22 (show l ≤ i by omega) (canonical_projects hp0)
  have hp : CanonicalInteriorOneRunPrefix values n blocks := by simpa only [he] using hp0
  have hj : JointPairBlockPrefix values n sad two blocks := by simpa only [he] using hj0
  rw [he]
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_13_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_5
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have he : i=n := by omega
  have hp0 := canonical_close_trailing PreH21 (show l ≤ i by omega) (show Zlength values ≤ i by omega)
  have hj0 := joint_advance PreH22 (show l ≤ i by omega) (canonical_projects hp0)
  have hp : CanonicalInteriorOneRunPrefix values n blocks := by simpa only [he] using hp0
  have hj : JointPairBlockPrefix values n sad two blocks := by simpa only [he] using hj0
  rw [he]
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_13_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_6
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have he : i=n := by omega
  have hp0 := canonical_close_trailing PreH22 (show l ≤ i by omega) (show Zlength values ≤ i by omega)
  have hj0 := joint_advance PreH23 (show l ≤ i by omega) (canonical_projects hp0)
  have hp : CanonicalInteriorOneRunPrefix values n blocks := by simpa only [he] using hp0
  have hj : JointPairBlockPrefix values n sad two blocks := by simpa only [he] using hj0
  rw [he]
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_13_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_7
  intro values n k a blocks allone ones i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hp := canonical_skip_nonone PreH19 PreH1
  have hj := joint_advance PreH20 (show i ≤ i+1 by omega) (canonical_projects hp)
  have hv : Znth (i+1-1) values 0 ≠ 1 := by simpa only [add_sub_cancel_right] using PreH1
  apply Automation.orp_intros_left
  Exists blocks (i+1)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_13_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_8
  intro values n k a blocks allone ones i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hp := canonical_skip_nonone PreH19 PreH1
  have hj := joint_advance PreH20 (show i ≤ i+1 by omega) (canonical_projects hp)
  have hv : Znth (i+1-1) values 0 ≠ 1 := by simpa only [add_sub_cancel_right] using PreH1
  apply Automation.orp_intros_left
  Exists blocks (i+1)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_13_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_9
  intro values n k a blocks allone ones i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth i_3 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  ||
  (EX blocks_2 : (List Int), EX i_4 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i_4) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_4 blocks_2) ” &&
  “ (JointPairBlockPrefix values i_4 sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hp := canonical_skip_nonone PreH19 PreH1
  have hj := joint_advance PreH20 (show i ≤ i+1 by omega) (canonical_projects hp)
  have hv : Znth (i+1-1) values 0 ≠ 1 := by simpa only [add_sub_cancel_right] using PreH1
  apply Automation.orp_intros_left
  Exists blocks (i+1)
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
