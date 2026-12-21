import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_spacing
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
local instance cf00p089PairBreaksContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089PairBreaksArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089PairBreaksEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_6_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_6_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_6_1
  left
  intro values n k a allone sad i two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.Int64Array.full a n values)
|--
  EX scan_savings : Int,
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
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) (0 : Int)) ” &&
  “ (scan_savings = (two + (Z.quot (0 : Int) 2))) ” &&
  “ (PairSavingsScan values (i + 1) two (0 : Int) scan_savings) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hb : i=0 ∨ Znth (i-1) values 0=1 := Or.inr PreH17
  have hs := pair_scan_start PreH13 PreH18 hb
  have hr := pair_suffix_restart PreH13 PreH1 (hb.imp_right Or.inl)
  Exists two
  simp only [show Z.quot (0 : Int) 2=0 from rfl,add_zero]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_6_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_6_2
  left
  intro values n k a allone sad i two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.Int64Array.full a n values)
|--
  EX scan_savings : Int,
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
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= two) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ (PairRunSuffix values (i + 1) (0 : Int)) ” &&
  “ (scan_savings = (two + (Z.quot (0 : Int) 2))) ” &&
  “ (PairSavingsScan values (i + 1) two (0 : Int) scan_savings) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hb : i=0 ∨ Znth (i-1) values 0=1 := Or.inl PreH17
  have hs := pair_scan_start PreH13 PreH18 hb
  have hr := pair_suffix_restart PreH13 PreH1 (hb.imp_right Or.inl)
  Exists two
  simp only [show Z.quot (0 : Int) 2=0 from rfl,add_zero]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_7_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_7_2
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((i + 1) + 1)) ” &&
  “ (PairRunSuffix values ((i + 1) + 1) (0 : Int)) ” &&
  “ (scan_savings_2 = ((two + (Z.quot run 2)) + (Z.quot (0 : Int) 2))) ” &&
  “ (PairSavingsScan values ((i + 1) + 1) (two + (Z.quot run 2)) (0 : Int) scan_savings_2) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have he : ¬AdjacentCoprime values i := by intro h; unfold GcdResult at PreH2; have := h.2; omega
  have hb : ¬AdjacentCoprime values (i+1-1) := by simpa only [add_sub_cancel_right] using he
  have hsn : PairSavingsScan values (i+1+1) (two+Z.quot run 2) 0 (two+Z.quot run 2) := by
    simpa only [PreH21] using pair_scan_break (show 0 ≤ i+1 by omega) PreH22 hb
  have hr := pair_suffix_restart (show 0 ≤ i+1 by omega) PreH3 (Or.inr (Or.inr hb))
  have hbounds := pair_scan_bounds (show 0 ≤ i+1 by omega) PreH22
  Exists (two+Z.quot run 2)
  simp only [show Z.quot (0 : Int) 2=0 from rfl,add_zero]
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_8_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_1
  intro values n k a allone sad i two run scan_savings PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "i" ) )) # Int |-> ((i + 1)))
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 (two + (Z.quot run 2))) ”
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 (two + (Z.quot run 2))) ”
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= n) ” &&
  “ (PairSavingsPrefix values n (two + (Z.quot run 2))) ”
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values))
  have he : i+1=n := by omega
  have hp : PairSavingsPrefix values n (two+Z.quot run 2) := by simpa only [he,PreH18] using PreH19.2.2
  have hb := pair_prefix_twice (show 0 ≤ n by omega) hp
  have hn := pair_prefix_bounds (show 0 ≤ n by omega) hp
  rw [he]
  apply Automation.orp_intros_right
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_8_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_2
  intro values n k a allone sad i two run scan_savings PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_2) ” &&
  “ ((Znth (i_2 - 1) values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_2 (two + (Z.quot run 2))) ”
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_3) ” &&
  “ ((Znth i_3 values (0 : Int)) = 1) ” &&
  “ (PairSavingsPrefix values i_3 (two + (Z.quot run 2))) ”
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= n) ” &&
  “ (PairSavingsPrefix values n (two + (Z.quot run 2))) ”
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
  “ ((0 : Int) <= (two + (Z.quot run 2))) ” &&
  “ ((2 * (two + (Z.quot run 2))) <= i_4) ” &&
  “ (i_4 = (0 : Int)) ” &&
  “ (PairSavingsPrefix values i_4 (two + (Z.quot run 2))) ”
  &&  ((( &( "i" ) )) # Int |-> (i_4))
  ** (naive_C_Rules.Int64Array.full a n values))
  have hp : PairSavingsPrefix values (i+1) (two+Z.quot run 2) := by simpa only [PreH19] using PreH20.2.2
  have hb := pair_prefix_twice (show 0 ≤ i+1 by omega) hp
  have hn := pair_prefix_bounds (show 0 ≤ i+1 by omega) hp
  apply Automation.orp_intros_right
  apply Automation.orp_intros_left
  Exists (i+1)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_8_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_3
  intro values n k a allone sad i two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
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
  have hp := pair_prefix_cross_one PreH1 PreH18
  have hv : Znth (i+1-1) values 0=1 := by simpa only [add_sub_cancel_right] using PreH1
  apply Automation.orp_intros_left
  Exists (i+1)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_8_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_4
  intro values n k a allone sad i two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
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
  have hp := pair_prefix_cross_one PreH1 PreH18
  have hv : Znth (i+1-1) values 0=1 := by simpa only [add_sub_cancel_right] using PreH1
  apply Automation.orp_intros_left
  Exists (i+1)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_8_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_entail_wit_8_5
  intro values n k a allone sad i two PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full a n values)
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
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
  have hp := pair_prefix_cross_one PreH1 PreH18
  have hv : Znth (i+1-1) values 0=1 := by simpa only [add_sub_cancel_right] using PreH1
  apply Automation.orp_intros_left
  Exists (i+1)
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
