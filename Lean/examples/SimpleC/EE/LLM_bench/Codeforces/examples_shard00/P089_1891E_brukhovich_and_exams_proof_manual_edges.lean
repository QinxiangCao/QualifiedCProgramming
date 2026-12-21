import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_edges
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
local instance cf00p089EdgesContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089EdgesArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089EdgesEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_3
  left
  intro values n k a i allone PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (CoprimeEdgePrefixCount values (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have he : i=n := by omega
  have ha : AllOnePrefix values n allone := by simpa only [he] using PreH11
  have hc := coprime_zero values
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_4_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_4_1
  left
  intro values n k a allone two i sad retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (two = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= (sad + 1)) ” &&
  “ ((sad + 1) <= (i + 1)) ” &&
  “ (CoprimeEdgePrefixCount values (i + 1) (sad + 1)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have he : AdjacentCoprime values i := ⟨by omega,by unfold GcdResult at PreH2; omega⟩
  have hc := coprime_hit PreH12 he PreH16
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_4_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_4_2
  left
  intro values n k a allone two i sad retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (two = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad <= (i + 1)) ” &&
  “ (CoprimeEdgePrefixCount values (i + 1) sad) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have he : ¬AdjacentCoprime values i := by intro h; unfold GcdResult at PreH2; have := h.2; omega
  have hc := coprime_miss he PreH16
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_5
  intro values n k a allone two i sad PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** (naive_C_Rules.Int64Array.full a n values)
|--
  (EX i_2 : Int,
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
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_2))
  ** (naive_C_Rules.Int64Array.full a n values))
  ||
  (EX i_3 : Int,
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
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_3))
  ** (naive_C_Rules.Int64Array.full a n values))
  ||
  (“ (n = ((@Zlength Int) (values))) ” &&
  “ (1 <= k) ” &&
  “ (k <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) <= 1000000000))) ” &&
  “ (allone = (0 : Int)) ” &&
  “ (AllOnePrefix values n allone) ” &&
  “ (CoprimeEdgePrefixCount values (n - 1) sad) ” &&
  “ ((0 : Int) <= sad) ” &&
  “ (sad < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= n) ” &&
  “ (PairSavingsPrefix values n two) ”
  &&  ((( &( "i" ) )) # Int |-> (n))
  ** (naive_C_Rules.Int64Array.full a n values))
  ||
  (EX i_4 : Int,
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
  “ ((0 : Int) <= i_4) ” &&
  “ (i_4 <= n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((2 * two) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 two) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values))
  have he : i=n-1 := by omega
  have hc : CoprimeEdgePrefixCount values (n-1) sad := by simpa only [he] using PreH14
  have hp : PairSavingsPrefix values 0 two := by simpa only [PreH8] using pair_zero (a:=values) (hi:=0) (by omega)
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  Exists (0 : Int)
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
