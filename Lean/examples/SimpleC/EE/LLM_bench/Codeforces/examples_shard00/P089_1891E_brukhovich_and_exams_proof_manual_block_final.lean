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
local instance cf00p089block_finalContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089block_finalArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089block_finalEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_14_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_14_1
  left
  intro values n k a blocks allone ones i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks_2) ” &&
  “ (ExamOptimizationSummary values sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  have hp : CanonicalInteriorOneRunPrefix values (Zlength values) blocks := by
    convert PreH18 using 1 <;> omega
  have hc := canonical_collection_full hp PreH20
  have hsad := coprime_full (show CoprimeEdgePrefixCount values (Zlength values-1) sad by simpa only [PreH2] using PreH16)
  have hpair : PairSavingsPrefix values (Zlength values) two := by simpa only [PreH2] using PreH17
  have hs := certificate_projects hsad hpair (canonical_projects hp) hc
  have hsummary := hs.2
  have hsafe := hs.1
  have he : i=n := by omega
  rw [he] at PreH18 PreH19
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_14_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_14_2
  left
  intro values n k a blocks allone ones i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks_2) ” &&
  “ (ExamOptimizationSummary values sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  have hp : CanonicalInteriorOneRunPrefix values (Zlength values) blocks := by
    convert PreH18 using 1 <;> omega
  have hc := canonical_collection_full hp PreH20
  have hsad := coprime_full (show CoprimeEdgePrefixCount values (Zlength values-1) sad by simpa only [PreH2] using PreH16)
  have hpair : PairSavingsPrefix values (Zlength values) two := by simpa only [PreH2] using PreH17
  have hs := certificate_projects hsad hpair (canonical_projects hp) hc
  have hsummary := hs.2
  have hsafe := hs.1
  have he : i=n := by omega
  rw [he] at PreH18 PreH19
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_14_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_14_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_14_3
  left
  intro values n k a blocks allone ones oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
|--
  EX blocks_2 : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (ones ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= oc) ” &&
  “ (oc <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = oc) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks_2) ” &&
  “ (JointPairBlockPrefix values n sad two blocks_2) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks_2) ” &&
  “ (ExamJointOptimizationCertificate values sad two blocks_2) ” &&
  “ (ExamOptimizationSummary values sad two blocks_2) ” &&
  “ (OptimizationSafetyBounds sad two blocks_2) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) oc blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones oc n)
  have hp : CanonicalInteriorOneRunPrefix values (Zlength values) blocks := by
    convert PreH17 using 1 <;> omega
  have hc := canonical_collection_full hp PreH19
  have hsad := coprime_full (show CoprimeEdgePrefixCount values (Zlength values-1) sad by simpa only [PreH2] using PreH15)
  have hpair : PairSavingsPrefix values (Zlength values) two := by simpa only [PreH2] using PreH16
  have hs := certificate_projects hsad hpair (canonical_projects hp) hc
  have hsummary := hs.2
  have hsafe := hs.1
  Exists blocks
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
