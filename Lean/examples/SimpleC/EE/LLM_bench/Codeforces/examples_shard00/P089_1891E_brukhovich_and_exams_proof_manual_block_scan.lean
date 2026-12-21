import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_scans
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
local instance cf00p089BlockScanContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089BlockScanArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089BlockScanEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_11_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_11_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_11_1
  intro values n k a blocks allone ones i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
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
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hs : CanonicalOneRunScanState values i i blocks := ⟨PreH19,fun j hj => by omega⟩
  apply Automation.orp_intros_right
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_11_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_11_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_11_2
  intro values n k a blocks allone ones i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (i = (0 : Int)) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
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
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= i) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (i - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth i values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values i i blocks_2) ” &&
  “ (JointPairBlockPrefix values i sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hs : CanonicalOneRunScanState values i i blocks := ⟨PreH19,fun j hj => by omega⟩
  apply Automation.orp_intros_left
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_12_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_12_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_12_1
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (l = (0 : Int)) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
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
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (l - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hs := canonical_run_extend PreH21 PreH1
  apply Automation.orp_intros_left
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_12_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_12_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_12_2
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  (EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (l = (0 : Int)) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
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
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= l) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ ((Znth (l - 1) values (0 : Int)) ≠ 1) ” &&
  “ ((Znth l values (0 : Int)) = 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalOneRunScanState values l (i + 1) blocks_2) ” &&
  “ (JointPairBlockPrefix values l sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n))
  have hs := canonical_run_extend PreH21 PreH1
  apply Automation.orp_intros_right
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
