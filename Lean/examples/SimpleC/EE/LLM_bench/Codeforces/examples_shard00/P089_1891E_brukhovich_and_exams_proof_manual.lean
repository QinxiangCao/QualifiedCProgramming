import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_optimality
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_block_append
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_pair_finish
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_block_final
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_block_close
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_block_scan
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_pair_breaks
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_all_one
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_safety
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_edges
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_greedy
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual_basic
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_auto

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
local instance cf00p089FinalCertificateContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089FinalCertificateArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089FinalCertificateEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))














theorem proof_of_solver_entail_wit_9_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_9_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_9_1
  left
  intro values n k a allone sad i two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hnn : ∀ j, 0 ≤ j ∧ j < Zlength values → 0 ≤ Znth j values 0 := by
    intro j hj
    exact (PreH6 j (by omega)).1
  have hnon : ∃ j, (0 ≤ j ∧ j < Zlength values) ∧ Znth j values 0 ≠ 1 := by
    rcases PreH8 with ⟨he,hall⟩ | ⟨he,j,hj,hv⟩
    · omega
    · exact ⟨j,by omega,hv⟩
  have hsad : CoprimeEdgePrefixCount values (Zlength values-1) sad := by simpa only [PreH2] using PreH9
  have hp : PairSavingsPrefix values (Zlength values) two := by
    have he : i=Zlength values := by omega
    simpa only [he] using PreH17
  have hp' : PairSavingsPrefix values n two := by simpa only [PreH2] using hp
  have hcert := canonical_certificate_nil hnn hnon hsad hp
  flat_entailer
  all_goals first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_9_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_9_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_9_2
  left
  intro values n k a allone sad i two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hnn : ∀ j, 0 ≤ j ∧ j < Zlength values → 0 ≤ Znth j values 0 := by
    intro j hj
    exact (PreH6 j (by omega)).1
  have hnon : ∃ j, (0 ≤ j ∧ j < Zlength values) ∧ Znth j values 0 ≠ 1 := by
    rcases PreH8 with ⟨he,hall⟩ | ⟨he,j,hj,hv⟩
    · omega
    · exact ⟨j,by omega,hv⟩
  have hsad : CoprimeEdgePrefixCount values (Zlength values-1) sad := by simpa only [PreH2] using PreH9
  have hp : PairSavingsPrefix values (Zlength values) two := by
    have he : i=Zlength values := by omega
    simpa only [he] using PreH17
  have hp' : PairSavingsPrefix values n two := by simpa only [PreH2] using hp
  have hcert := canonical_certificate_nil hnn hnon hsad hp
  flat_entailer
  all_goals first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_9_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_9_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_9_3
  left
  intro values n k a allone sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two (@List.nil Int)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hnn : ∀ j, 0 ≤ j ∧ j < Zlength values → 0 ≤ Znth j values 0 := by
    intro j hj
    exact (PreH6 j (by omega)).1
  have hnon : ∃ j, (0 ≤ j ∧ j < Zlength values) ∧ Znth j values 0 ≠ 1 := by
    rcases PreH8 with ⟨he,hall⟩ | ⟨he,j,hj,hv⟩
    · omega
    · exact ⟨j,by omega,hv⟩
  have hsad : CoprimeEdgePrefixCount values (Zlength values-1) sad := by simpa only [PreH2] using PreH9
  have hp : PairSavingsPrefix values (Zlength values) two := by
    simpa only [PreH2] using PreH16
  have hp' : PairSavingsPrefix values n two := by simpa only [PreH2] using hp
  have hcert := canonical_certificate_nil hnn hnon hsad hp
  flat_entailer
  all_goals first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
