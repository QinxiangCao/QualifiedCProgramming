import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_joint_profile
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
local instance cf00p089BlockAppendContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089BlockAppendArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089BlockAppendEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_13_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_13_1
  intro values n k a blocks allone ones l i oc sad two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.seg ones (0 : Int) (oc + 1) (blocks ++ ((i - l) :: (@List.nil Int))))
  ** (naive_C_Rules.IntArray.undef_seg ones (oc + 1) n)
  ** (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> (i))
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
  “ ((0 : Int) <= (oc + 1)) ” &&
  “ ((oc + 1) <= i_2) ” &&
  “ (((@Zlength Int) (blocks_2)) = (oc + 1)) ” &&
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
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) (oc + 1) blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones (oc + 1) n))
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
  “ ((0 : Int) <= (oc + 1)) ” &&
  “ ((oc + 1) <= i_3) ” &&
  “ (((@Zlength Int) (blocks_2)) = (oc + 1)) ” &&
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
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) (oc + 1) blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones (oc + 1) n))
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
  “ ((0 : Int) <= (oc + 1)) ” &&
  “ ((oc + 1) <= n) ” &&
  “ (((@Zlength Int) (blocks_2)) = (oc + 1)) ” &&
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
  ** (naive_C_Rules.IntArray.seg ones (0 : Int) (oc + 1) blocks_2)
  ** (naive_C_Rules.IntArray.undef_seg ones (oc + 1) n))
  have hli : l < i := by
    by_contra hn
    have he : l=i := by omega
    exact PreH3 (by simpa only [he] using PreH20)
  have hblock : InteriorOneBlock values l i := ⟨by omega,by omega,PreH19,PreH3,PreH23.2⟩
  have hprofile := canonical_append_closed PreH23.1 hblock
  have hsad : ExamSadness values sad := by
    apply coprime_full
    simpa only [PreH5] using PreH21
  have hp : PairSavingsPrefix values (Zlength values) two := by simpa only [PreH5] using PreH22
  have hjoint := canonical_joint_prefix hp hsad hprofile
  have hcert := canonical_collection_append (len:=i-l) PreH25
  have hlen : Zlength (blocks++[i-l])=oc+1 := by rw [snoc_length,PreH18]
  Right
  Left
  Exists (blocks++[i-l]) i
  flat_entailer
  all_goals first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
