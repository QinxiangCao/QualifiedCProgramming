import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_charge
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_transition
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
local instance cf00p089PairFinishContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089PairFinishArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089PairFinishEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_7_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_7_1
  left
  intro values n k a allone sad i two run scan_savings retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change (naive_C_Rules.Int64Array.full a n values)
|--
  EX scan_savings_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= (run + 1)) ” &&
  “ ((run + 1) <= ((i + 1) + 1)) ” &&
  “ (PairRunSuffix values ((i + 1) + 1) (run + 1)) ” &&
  “ (scan_savings_2 = (two + (Z.quot (run + 1) 2))) ” &&
  “ (PairSavingsScan values ((i + 1) + 1) two (run + 1) scan_savings_2) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hedge : AdjacentCoprime values i := by
    refine ⟨by omega,?_⟩
    unfold GcdResult at PreH2
    omega
  have hedge' : AdjacentCoprime values (i+1-1) := by simpa only [Int.add_sub_cancel] using hedge
  obtain ⟨hscan,hrun⟩ := pair_scan_coprime_step PreH20 PreH22 PreH3 hedge'
  have hquot : Z.quot (run+1) 2=(run+1)/2 := by
    unfold Z.quot
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  Exists (two+(run+1)/2)
  flat_entailer
  all_goals first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_10
  intro values n k a allone sad two retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.IntArray.undef_full retval n)
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  (EX blocks : (List Int), EX i : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ ((Znth (i - 1) values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i blocks) ” &&
  “ (JointPairBlockPrefix values i sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) n))
  ||
  (EX blocks : (List Int), EX i_2 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ ((Znth i_2 values (0 : Int)) ≠ 1) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_2 blocks) ” &&
  “ (JointPairBlockPrefix values i_2 sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) n))
  ||
  (EX blocks : (List Int),
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values n blocks) ” &&
  “ (JointPairBlockPrefix values n sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) n))
  ||
  (EX blocks : (List Int), EX i_3 : Int,
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (((@Zlength Int) (blocks)) = (0 : Int)) ” &&
  “ (i_3 = (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ (PairSavingsPrefix values n two) ” &&
  “ (CanonicalInteriorOneRunPrefix values i_3 blocks) ” &&
  “ (JointPairBlockPrefix values i_3 sad two blocks) ” &&
  “ (CanonicalExamBlockCollectionCertificate values sad two blocks) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values)
  ** (naive_C_Rules.IntArray.seg retval (0 : Int) (0 : Int) blocks)
  ** (naive_C_Rules.IntArray.undef_seg retval (0 : Int) n))
  have hsad : ExamSadness values sad := by
    apply coprime_full
    simpa only [PreH2] using PreH9
  have hp : PairSavingsPrefix values (Zlength values) two := by simpa only [PreH2] using PreH10
  have hjoint := joint_empty (limit:=0) hp hsad (by omega)
  have hprofile : CanonicalInteriorOneRunPrefix values 0 [] := canonical_empty (by omega)
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg retval n)
  Right
  Right
  Right
  Exists ([] : List Int) (0 : Int)
  have hempty : emp |-- naive_C_Rules.IntArray.seg retval 0 0 [] := by
    intro heap hh
    exact (naive_C_Rules.IntArray.seg_empty retval 0 0).2 heap ⟨rfl,hh⟩
  flat_entailer
  all_goals first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
