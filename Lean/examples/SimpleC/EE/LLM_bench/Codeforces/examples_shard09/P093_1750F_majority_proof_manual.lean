import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_vc_finish
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_wvalue
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_dp_correct
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_vc_steps
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_vc_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_proof_auto

set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SumLib CF09P093 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩


theorem proof_of_solver_safety_wit_36 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_36 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_36
  left
  intro n m lA lBrow lP lQ lpow2 i A Brow P Q pow2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full pow2 i lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 i (n + 2))
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) * 2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) * 2)) ”
  have hn0 : 0≤(Znth (i - 1) lpow2 (0 : Int)) ∧ (Znth (i - 1) lpow2 (0 : Int))<m := by
    rw [PreH17 ((i - 1)) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_51 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_51 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_51
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "Lmax" ) )) # Int |->_)
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ”
  rw [quot_nonnegative _ _ (by omega) (by omega)]
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_54 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_54 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_54
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) ”
  have hn0 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH36 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hr0 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_55 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_55 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_55
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m))) ”
  have hn0 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH36 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hr0 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_57 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_57 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_57
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)))) ”
  have hn0 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH36 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hr0 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_68 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_68 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_68
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”
  have hn0 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH43 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hn1 : 0≤(Znth (((i - j) - j) - 1) lQ (0 : Int)) ∧ (Znth (((i - j) - j) - 1) lQ (0 : Int))<m := by
    rw [PreH45]
    exact dpq_nth_bounds m n (i-1) ((((i - j) - j) - 1)) (by omega) (by omega)
  have hr0 := rem_signed_bounds (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) m (by omega)
  have hr1 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_70 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_70 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_70
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) ”
  have hn0 : 0≤(Znth (((i - j) - j) - 1) lQ (0 : Int)) ∧ (Znth (((i - j) - j) - 1) lQ (0 : Int))<m := by
    rw [PreH41]
    exact dpq_nth_bounds m n (i-1) ((((i - j) - j) - 1)) (by omega) (by omega)
  have hr0 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_72 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_72 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_72
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”
  have hn0 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH44]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hn1 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH43 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hn2 : 0≤(Znth (((i - j) - j) - 1) lQ (0 : Int)) ∧ (Znth (((i - j) - j) - 1) lQ (0 : Int))<m := by
    rw [PreH45]
    exact dpq_nth_bounds m n (i-1) ((((i - j) - j) - 1)) (by omega) (by omega)
  have hr0 := rem_signed_bounds (((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) m (by omega)
  have hr1 := rem_signed_bounds (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) m (by omega)
  have hr2 := rem_signed_bounds (1) m (by omega)
  have hsprod := safe_product (Znth j lA 0) (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m) m hn0 hr0 ⟨by omega,by omega⟩
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_74 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_74 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_74
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) ”
  have hn0 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH40]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hn1 : 0≤(Znth (((i - j) - j) - 1) lQ (0 : Int)) ∧ (Znth (((i - j) - j) - 1) lQ (0 : Int))<m := by
    rw [PreH41]
    exact dpq_nth_bounds m n (i-1) ((((i - j) - j) - 1)) (by omega) (by omega)
  have hr0 := rem_signed_bounds (((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) m (by omega)
  have hr1 := rem_signed_bounds (1) m (by omega)
  have hsprod := safe_product (Znth j lA 0) (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m) m hn0 hr0 ⟨by omega,by omega⟩
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_76 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_76 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_76
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m))) ”
  have hn0 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH38]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hn1 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH37 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hr0 := rem_signed_bounds (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) m (by omega)
  have hr1 := rem_signed_bounds (1) m (by omega)
  have hsprod := safe_product (Znth j lA 0) (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) m hn0 hr0 ⟨by omega,by omega⟩
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_78 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_78 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_78
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Znth j lA (0 : Int)) * (Z.rem 1 m)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth j lA (0 : Int)) * (Z.rem 1 m))) ”
  have hn0 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH20]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hr0 := rem_signed_bounds (1) m (by omega)
  have hsprod := safe_product (Znth j lA 0) (Z.rem 1 m) m hn0 hr0 ⟨by omega,by omega⟩
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_80 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_80 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_80
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”
  rw [Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hn1 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH44]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hn2 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH43 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hn3 : 0≤(Znth (((i - j) - j) - 1) lQ (0 : Int)) ∧ (Znth (((i - j) - j) - 1) lQ (0 : Int))<m := by
    rw [PreH45]
    exact dpq_nth_bounds m n (i-1) ((((i - j) - j) - 1)) (by omega) (by omega)
  have hr0 := rem_signed_bounds (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) m (by omega)
  have hr1 := rem_signed_bounds (((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) m (by omega)
  have hr2 := rem_signed_bounds (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) m (by omega)
  have hr3 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_82 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_82 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_82
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int)))) ”
  rw [Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hn1 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH40]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hn2 : 0≤(Znth (((i - j) - j) - 1) lQ (0 : Int)) ∧ (Znth (((i - j) - j) - 1) lQ (0 : Int))<m := by
    rw [PreH41]
    exact dpq_nth_bounds m n (i-1) ((((i - j) - j) - 1)) (by omega) (by omega)
  have hr0 := rem_signed_bounds (((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m))) m (by omega)
  have hr1 := rem_signed_bounds (((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int)))) m (by omega)
  have hr2 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_84 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_84 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_84
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int)))) ”
  rw [Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hn1 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH38]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hn2 : 0≤(Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int)) ∧ (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))<m := by
    rw [PreH37 (((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hr0 := rem_signed_bounds (((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m))) m (by omega)
  have hr1 := rem_signed_bounds (((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m)) m (by omega)
  have hr2 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_86 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_86 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_86
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "D" ) )) # Int |-> ((((i - j) - j) - 1)))
  ** ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int)))) ”
  rw [Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hn1 : 0≤(Znth j lA (0 : Int)) ∧ (Znth j lA (0 : Int))<m := by
    rw [PreH20]
    exact dpa_nth_bounds m n (i-1) (j) (by omega) (by omega)
  have hr0 := rem_signed_bounds (((Znth j lA (0 : Int)) * (Z.rem 1 m))) m (by omega)
  have hr1 := rem_signed_bounds (1) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_96 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_96 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_96
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m)) ”
  have hn0 : 0≤(Znth (i - 1) lpow2 (0 : Int)) ∧ (Znth (i - 1) lpow2 (0 : Int))<m := by
    rw [PreH17 ((i - 1)) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  have hr0 := rem_signed_bounds (((Znth (i - 1) lpow2 (0 : Int)) - blocked)) m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_98 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_98 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_98
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ (((Znth (i - 1) lpow2 (0 : Int)) - blocked) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - 1) lpow2 (0 : Int)) - blocked)) ”
  have hn0 : 0≤(Znth (i - 1) lpow2 (0 : Int)) ∧ (Znth (i - 1) lpow2 (0 : Int))<m := by
    rw [PreH17 ((i - 1)) ⟨by omega,by omega⟩]
    exact pow2_bounds _ m (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_108 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_108 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_108
  left
  intro n m lA lpow2 lQ lBrow lP i q blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth q lBrow (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth q lBrow (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (Znth q lBrow (0 : Int)))) ”
  have hn0 : 0≤(Znth q lBrow (0 : Int)) ∧ (Znth q lBrow (0 : Int))<m := by
    rw [PreH26 q ⟨by omega,by omega⟩]
    exact brow_bounds _ _ _ _ _ (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_110 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_110 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_110
  left
  intro n m lA lpow2 lQ lBrow lP i q blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "c" ) )) # Int64 |-> ((Znth i lA (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((run + (Znth i lA (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (Znth i lA (0 : Int)))) ”
  have hn0 : 0≤(Znth i lA (0 : Int)) ∧ (Znth i lA (0 : Int))<m := by
    rw [PreH22]
    exact dpa_nth_bounds m n i (i) (by omega) (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_safety_wit_124 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_124 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_safety_wit_124
  left
  intro n m lA lpow2 lQ lBrow lP i t blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full P (n + 2) lP)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "t" ) )) # Int |-> (t))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
|--
  “ (((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int)))) ”
  have hn0 : 0≤(Znth (i + t) lQ (0 : Int)) ∧ (Znth (i + t) lQ (0 : Int))<m := by
    rw [PreH22]
    exact qpartial_nth_bounds m n i t ((i + t)) (by omega) (by omega)
  have hn1 : 0≤(Znth t lP (0 : Int)) ∧ (Znth t lP (0 : Int))<m := by
    rw [PreH25 t ⟨by omega,by omega⟩]
    exact run_bounds _ _ _ _ _ (by omega)
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_1
  left
  intro n m retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4
  change (naive_C_Rules.Int64Array.undef_full retval_5 (n + 2))
  ** (naive_C_Rules.Int64Array.undef_full retval_4 (n + 2))
  ** (naive_C_Rules.Int64Array.undef_full retval_3 (n + 2))
  ** (naive_C_Rules.Int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.undef_full retval (n + 2))
|--
  EX lA : (List Int), EX lBrow : (List Int), EX lP : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 2)) ” &&
  “ (((@Zlength Int) (lA)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (lBrow)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (lP)) = (0 : Int)) ” &&
  “ (lA = (Zeros ((0 : Int)))) ” &&
  “ (lBrow = (Zeros ((0 : Int)))) ” &&
  “ (lP = (Zeros ((0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full retval (0 : Int) lA)
  ** (naive_C_Rules.Int64Array.undef_seg retval (0 : Int) (n + 2))
  ** (naive_C_Rules.Int64Array.full retval_4 (0 : Int) lBrow)
  ** (naive_C_Rules.Int64Array.undef_seg retval_4 (0 : Int) (n + 2))
  ** (naive_C_Rules.Int64Array.full retval_5 (0 : Int) lP)
  ** (naive_C_Rules.Int64Array.undef_seg retval_5 (0 : Int) (n + 2))
  ** (naive_C_Rules.Int64Array.undef_full retval_2 ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.undef_full retval_3 (n + 2))
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([])
  simp only [Zeros,Int.toNat_zero,List.replicate_zero,Zlength_nil]
  sep_apply (naive_C_Rules.Int64Array.undef_full_to_undef_seg retval (n+2))
  sep_apply (naive_C_Rules.Int64Array.undef_full_to_undef_seg retval_4 (n+2))
  sep_apply (naive_C_Rules.Int64Array.undef_full_to_undef_seg retval_5 (n+2))
  entailer!
  sep_apply_right ((naive_C_Rules.Int64Array.full_empty retval 0).2)
  sep_apply_right ((naive_C_Rules.Int64Array.full_empty retval_4 0).2)
  sep_apply_right ((naive_C_Rules.Int64Array.full_empty retval_5 0).2)
  entailer!

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_2
  left
  intro n m lA lBrow lP i A Brow P Q pow2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.Int64Array.full P (i + 1) (lP ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg P (i + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Brow (i + 1) (lBrow ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full A (i + 1) (lA ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg A (i + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.undef_full Q ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.undef_full pow2 (n + 2))
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 2)) ” &&
  “ (((@Zlength Int) (lA_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (i + 1)) ” &&
  “ (((@Zlength Int) (lP_2)) = (i + 1)) ” &&
  “ (lA_2 = (Zeros ((i + 1)))) ” &&
  “ (lBrow_2 = (Zeros ((i + 1)))) ” &&
  “ (lP_2 = (Zeros ((i + 1)))) ”
  &&  (naive_C_Rules.Int64Array.full A (i + 1) lA_2)
  ** (naive_C_Rules.Int64Array.undef_seg A (i + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Brow (i + 1) lBrow_2)
  ** (naive_C_Rules.Int64Array.undef_seg Brow (i + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full P (i + 1) lP_2)
  ** (naive_C_Rules.Int64Array.undef_seg P (i + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.undef_full Q ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.undef_full pow2 (n + 2))
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA++[0])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow++[0])
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP++[0])
  have hA:lA++[0]=Zeros (i+1):=by rw [PreH11,zeros_snoc i (by omega)]
  have hB:lBrow++[0]=Zeros (i+1):=by rw [PreH12,zeros_snoc i (by omega)]
  have hP:lP++[0]=Zeros (i+1):=by rw [PreH13,zeros_snoc i (by omega)]
  simp only [Zlength_app,Zlength_cons,Zlength_nil]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_3
  left
  intro n m lA lBrow lP i A Brow P Q pow2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.Int64Array.full A i lA)
  ** (naive_C_Rules.Int64Array.undef_seg A i (n + 2))
  ** (naive_C_Rules.Int64Array.full Brow i lBrow)
  ** (naive_C_Rules.Int64Array.undef_seg Brow i (n + 2))
  ** (naive_C_Rules.Int64Array.full P i lP)
  ** (naive_C_Rules.Int64Array.undef_seg P i (n + 2))
  ** (naive_C_Rules.Int64Array.undef_full Q ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.undef_full pow2 (n + 2))
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ)) = (0 : Int)) ” &&
  “ (lQ = (Zeros ((0 : Int)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  ** (naive_C_Rules.Int64Array.full Q (0 : Int) lQ)
  ** (naive_C_Rules.Int64Array.undef_seg Q (0 : Int) ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.undef_full pow2 (n + 2))
  have hi:i=n+2:=by omega
  simp only [hi] at *
  sep_apply ((naive_C_Rules.Int64Array.undef_seg_empty A (n+2)).1)
  sep_apply ((naive_C_Rules.Int64Array.undef_seg_empty Brow (n+2)).1)
  sep_apply ((naive_C_Rules.Int64Array.undef_seg_empty P (n+2)).1)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([])
  simp only [Zeros,Int.toNat_zero,List.replicate_zero,Zlength_nil]
  sep_apply (naive_C_Rules.Int64Array.undef_full_to_undef_seg Q (2*n+4))
  entailer!

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_4
  left
  intro n m lA lBrow lP lQ i A Brow P Q pow2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.Int64Array.full Q (i + 1) (lQ ++ ((0 : Int) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg Q (i + 1) ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
  ** (naive_C_Rules.Int64Array.undef_full pow2 (n + 2))
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ_2)) = (i + 1)) ” &&
  “ (lQ_2 = (Zeros ((i + 1)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  ** (naive_C_Rules.Int64Array.full Q (i + 1) lQ_2)
  ** (naive_C_Rules.Int64Array.undef_seg Q (i + 1) ((2 * n) + 4))
  ** (naive_C_Rules.Int64Array.undef_full pow2 (n + 2))
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ++[0])
  have hQ:lQ++[0]=Zeros (i+1):=by rw [PreH15,zeros_snoc i (by omega)]
  simp only [Zlength_app,Zlength_cons,Zlength_nil]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_5
  left
  intro n m lA lBrow lP lQ i A Brow P Q pow2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (((pow2 + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Z.rem 1 m)))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 1 (n + 2))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
  ** (naive_C_Rules.Int64Array.full Q i lQ)
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ_2 : (List Int), EX lpow2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (lQ_2 = (Zeros (((2 * n) + 4)))) ” &&
  “ (((@Zlength Int) (lpow2)) = 1) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < 1)) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.seg pow2 0 1 lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 1 (n + 2))
  have hi:i=2*n+4:=by omega
  simp only [hi] at *
  have hp:∀k:Int,0≤k ∧ k<1 → Znth k [Z.rem 1 m] 0=Pow2Mod k m:=by
    intro k hk
    have hk0:k=0:=by omega
    subst k
    simp only [Znth0_cons,Pow2Mod,if_neg (show ¬(0:Int)<0 by omega),Int.toNat_zero,pow_zero]
    exact rem_nonnegative 1 m (by omega)
  sep_apply (naive_C_Rules.Int64Array.seg_single pow2 0 (Z.rem 1 m))
  simp only [Int.zero_add]
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) ([Z.rem 1 m])
  simp only [Zlength_cons,Zlength_nil]
  entailer!

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_6
  left
  intro n m lA lBrow lP lQ lpow2 i A Brow P Q pow2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.Int64Array.full pow2 (i + 1) (lpow2 ++ ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) * 2) m) :: (@List.nil Int))))
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (i + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
|--
  EX lA_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX lQ_2 : (List Int), EX lpow2_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (Zeros ((n + 2)))) ” &&
  “ (lBrow_2 = (Zeros ((n + 2)))) ” &&
  “ (lP_2 = (Zeros ((n + 2)))) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (lQ_2 = (Zeros (((2 * n) + 4)))) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full pow2 (i + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (i + 1) (n + 2))
  have hp:=pow2_table_extend lpow2 i m (by omega) (by omega) PreH16 PreH17
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2++[Z.rem (Znth (i-1) lpow2 0*2) m])
  simp only [Zlength_app,Zlength_cons,Zlength_nil]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_7
  left
  intro n m lA lBrow lP lQ lpow2 i A Brow P Q pow2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full pow2 i lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 i (n + 2))
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((1 - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((1 - 1)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hi:i=n+1:=by omega
  simp only [hi] at *
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  have ha:DPA m n (1-1)=Zeros (n+2):=rfl
  have hq:DPQ m n (1-1)=Zeros (2*n+4):=rfl
  rw [ha,hq]
  entailer!

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_8
  left
  intro n m lA lpow2 lQ lBrow lP i A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= i) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((0 : Int) = (RowBlocked (m) (n) (i) ((1 - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < 1)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  have hz:RowBlocked m n i (1-1)=0:=rfl
  have hb:∀jj:Int,1≤jj ∧ jj<1 → Znth jj lBrow 0=RowBrow m n i jj:=by intro jj hj; omega
  rw [hz]
  entailer!

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_9
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  “ ((0 : Int) <= ((i - j) - (Z.quot (((i - j) + j) + 2) 2))) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) < (n + 1)) ” &&
  “ (blocked <= 9223372036854775807) ” &&
  “ (m <= 9223372036854775807) ” &&
  “ ((Z.rem 1 m) <= 9223372036854775807) ” &&
  “ (blocked >= (-9223372036854775808)) ” &&
  “ (m >= (-9223372036854775808)) ” &&
  “ ((Z.rem 1 m) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((i - j) <= INT_MAX) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ ((i - j) >= INT_MIN) ” &&
  “ ((Z.quot (((i - j) + j) + 2) 2) >= INT_MIN) ” &&
  “ (((i - j) - (Z.quot (((i - j) + j) + 2) 2)) >= 1) ” &&
  “ (j < i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((j - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < j)) -> (((@Znth Int) (jj) (lBrow) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  ((( &( "Lmax" ) )) # Int |-> (((i - j) - (Z.quot (((i - j) + j) + 2) 2))))
  ** ((( &( "z0" ) )) # Int |-> ((Z.quot (((i - j) + j) + 2) 2)))
  ** ((( &( "w" ) )) # Int64 |-> ((Z.rem 1 m)))
  ** ((( &( "d" ) )) # Int |-> ((i - j)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "blocked" ) )) # Int64 |-> (blocked))
  ** ((( &( "A" ) )) # Ptr |-> (A))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** ((( &( "pow2" ) )) # Ptr |-> (pow2))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** ((( &( "Q" ) )) # Ptr |-> (Q))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** ((( &( "Brow" ) )) # Ptr |-> (Brow))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** ((( &( "P" ) )) # Ptr |-> (P))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
  have hr:=rem_signed_bounds 1 m (by omega)
  have hquot:Z.quot ((i-j)+j+2) 2=((i-j)+j+2)/2:=quot_nonnegative _ _ (by omega) (by omega)
  simp only [hquot] at *
  entailer! <;> simp only [INT_MIN,INT_MAX] <;> omega

theorem proof_of_solver_entail_wit_11_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_1
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hL:1≤(i-j)-Z.quot ((i-j)+j+2) 2:=by omega
  have hD:0≤i-j-j-1:=by omega
  have hw:(Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)=Wfun lQ (i-j) j m:=by
    have hh:=wvalue_eq lpow2 lQ i j m n ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega) PreH43 (by
      intro k
      rw [PreH45]
      exact (dpq_nth_bounds m n (i-1) k (by omega) (by omega)).1)
    simpa only [WValue,if_pos hL,if_pos hD] using hh
  have hv:((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m))=RowBrow m n i j:=by
    rw [hw]
    exact brow_value m n i j lA lQ PreH44 PreH45 (by omega) (by omega)
  rw [hv,Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hbrow:0≤RowBrow m n i j ∧ RowBrow m n i j<m:=brow_bounds _ _ _ _ _ (by omega)
  have hstep:Z.rem (blocked+RowBrow m n i j) m=RowBlocked m n i j:=by
    rw [rem_nonnegative _ m (by omega),PreH46,←row_blocked_step m n i j (by omega)]
  have hnew:∀jj:Int,1≤jj ∧ jj<j+1 → Znth jj (replace_Znth j (RowBrow m n i j) lBrow) 0=RowBrow m n i jj:=by
    intro jj hjj
    by_cases he:jj=j
    · subst jj
      exact Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩
    · rw [Znth_replace_Znth_Diff 0 lBrow j jj _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)]
      exact PreH47 jj ⟨by omega,by omega⟩
  have hresult:=mod_bounds (blocked+RowBrow m n i j) m (by omega)
  rw [←rem_nonnegative _ m (by omega),hstep] at hresult
  rw [hstep]
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth j (RowBrow m n i j) lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  simp only [Zlength_replace_Znth,add_sub_cancel_right]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_11_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_2
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hL:¬(1≤(i-j)-Z.quot ((i-j)+j+2) 2):=by omega
  have hD:0≤i-j-j-1:=by omega
  have hw:(Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)=Wfun lQ (i-j) j m:=by
    have hh:=wvalue_eq lpow2 lQ i j m n ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega) PreH39 (by
      intro k
      rw [PreH41]
      exact (dpq_nth_bounds m n (i-1) k (by omega) (by omega)).1)
    simpa only [WValue,if_neg hL,if_pos hD] using hh
  have hv:((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((Z.rem 1 m) + (Znth (((i - j) - j) - 1) lQ (0 : Int))) m)) m))=RowBrow m n i j:=by
    rw [hw]
    exact brow_value m n i j lA lQ PreH40 PreH41 (by omega) (by omega)
  rw [hv,Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hbrow:0≤RowBrow m n i j ∧ RowBrow m n i j<m:=brow_bounds _ _ _ _ _ (by omega)
  have hstep:Z.rem (blocked+RowBrow m n i j) m=RowBlocked m n i j:=by
    rw [rem_nonnegative _ m (by omega),PreH42,←row_blocked_step m n i j (by omega)]
  have hnew:∀jj:Int,1≤jj ∧ jj<j+1 → Znth jj (replace_Znth j (RowBrow m n i j) lBrow) 0=RowBrow m n i jj:=by
    intro jj hjj
    by_cases he:jj=j
    · subst jj
      exact Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩
    · rw [Znth_replace_Znth_Diff 0 lBrow j jj _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)]
      exact PreH43 jj ⟨by omega,by omega⟩
  have hresult:=mod_bounds (blocked+RowBrow m n i j) m (by omega)
  rw [←rem_nonnegative _ m (by omega),hstep] at hresult
  rw [hstep]
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth j (RowBrow m n i j) lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  simp only [Zlength_replace_Znth,add_sub_cancel_right]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_11_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_3
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hL:1≤(i-j)-Z.quot ((i-j)+j+2) 2:=by omega
  have hD:¬(0≤i-j-j-1):=by omega
  have hw:(Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)=Wfun lQ (i-j) j m:=by
    have hh:=wvalue_eq lpow2 lQ i j m n ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega) PreH37 (by
      intro k
      rw [PreH39]
      exact (dpq_nth_bounds m n (i-1) k (by omega) (by omega)).1)
    simpa only [WValue,if_pos hL,if_neg hD] using hh
  have hv:((Z.rem ((Znth j lA (0 : Int)) * (Z.rem ((((Z.rem 1 m) + (Znth ((i - j) - (Z.quot (((i - j) + j) + 2) 2)) lpow2 (0 : Int))) - (Z.rem 1 m)) + m) m)) m))=RowBrow m n i j:=by
    rw [hw]
    exact brow_value m n i j lA lQ PreH38 PreH39 (by omega) (by omega)
  rw [hv,Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hbrow:0≤RowBrow m n i j ∧ RowBrow m n i j<m:=brow_bounds _ _ _ _ _ (by omega)
  have hstep:Z.rem (blocked+RowBrow m n i j) m=RowBlocked m n i j:=by
    rw [rem_nonnegative _ m (by omega),PreH40,←row_blocked_step m n i j (by omega)]
  have hnew:∀jj:Int,1≤jj ∧ jj<j+1 → Znth jj (replace_Znth j (RowBrow m n i j) lBrow) 0=RowBrow m n i jj:=by
    intro jj hjj
    by_cases he:jj=j
    · subst jj
      exact Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩
    · rw [Znth_replace_Znth_Diff 0 lBrow j jj _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)]
      exact PreH41 jj ⟨by omega,by omega⟩
  have hresult:=mod_bounds (blocked+RowBrow m n i j) m (by omega)
  rw [←rem_nonnegative _ m (by omega),hstep] at hresult
  rw [hstep]
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth j (RowBrow m n i j) lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  simp only [Zlength_replace_Znth,add_sub_cancel_right]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_11_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_11_4
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.Int64Array.full Brow (n + 2) ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((0 : Int) <= (Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m)) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) ((i - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ ((Z.rem (blocked + (Znth j ((@replace_Znth Int) (j) ((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m)) (lBrow)) (0 : Int))) m) = (RowBlocked (m) (n) (i) (((j + 1) - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < (j + 1))) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hL:¬(1≤(i-j)-Z.quot ((i-j)+j+2) 2):=by omega
  have hD:¬(0≤i-j-j-1):=by omega
  have hw:(Z.rem 1 m)=Wfun lQ (i-j) j m:=by
    have hh:=wvalue_eq lpow2 lQ i j m n ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega) PreH19 (by
      intro k
      rw [PreH21]
      exact (dpq_nth_bounds m n (i-1) k (by omega) (by omega)).1)
    simpa only [WValue,if_neg hL,if_neg hD] using hh
  have hv:((Z.rem ((Znth j lA (0 : Int)) * (Z.rem 1 m)) m))=RowBrow m n i j:=by
    rw [hw]
    exact brow_value m n i j lA lQ PreH20 PreH21 (by omega) (by omega)
  rw [hv,Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩]
  have hbrow:0≤RowBrow m n i j ∧ RowBrow m n i j<m:=brow_bounds _ _ _ _ _ (by omega)
  have hstep:Z.rem (blocked+RowBrow m n i j) m=RowBlocked m n i j:=by
    rw [rem_nonnegative _ m (by omega),PreH22,←row_blocked_step m n i j (by omega)]
  have hnew:∀jj:Int,1≤jj ∧ jj<j+1 → Znth jj (replace_Znth j (RowBrow m n i j) lBrow) 0=RowBrow m n i jj:=by
    intro jj hjj
    by_cases he:jj=j
    · subst jj
      exact Znth_replace_Znth_Same 0 lBrow j _ ⟨by omega,by omega⟩
    · rw [Znth_replace_Znth_Diff 0 lBrow j jj _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)]
      exact PreH23 jj ⟨by omega,by omega⟩
  have hresult:=mod_bounds (blocked+RowBrow m n i j) m (by omega)
  rw [←rem_nonnegative _ m (by omega),hstep] at hresult
  rw [hstep]
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth j (RowBrow m n i j) lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  simp only [Zlength_replace_Znth,add_sub_cancel_right]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_12 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_12 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_12
  left
  intro n m lA lpow2 lQ lBrow lP i j blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  change (naive_C_Rules.Int64Array.full A (n + 2) ((@replace_Znth Int) (i) ((Z.rem ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) m)) (lA)))
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hji:j=i:=by omega
  simp only [hji] at *
  have hv:((Z.rem ((Z.rem ((Znth (i - 1) lpow2 (0 : Int)) - blocked) m) + m) m))=ARowVal lA lQ i m:=row_a_value m n i blocked lpow2 lA lQ (by omega) (by omega) (PreH17 (i-1) ⟨by omega,by omega⟩) PreH18 PreH19 PreH20
  rw [hv]
  have hanew:replace_Znth i (ARowVal lA lQ i m) lA=DPA m n i:=by
    rw [PreH18,PreH19]
    exact (dpa_step m n i (by omega)).symm
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth i (ARowVal lA lQ i m) lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  simp only [Zlength_replace_Znth]
  entailer!

theorem proof_of_solver_entail_wit_13 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_13
  left
  intro n m lA lpow2 lQ lBrow lP i blocked A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((0 : Int) = (RowRun (m) (n) (i) ((0 : Int)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (0 : Int))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  have hzero:RowRun m n i 0=0:=rfl
  have hp:∀qq:Int,0≤qq ∧ qq<0 → Znth qq lP 0=RowP m n i qq:=by intro qq h; omega
  rw [hzero]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_14_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_14_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_14_1
  left
  intro n m lA lpow2 lQ lBrow lP i q blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (naive_C_Rules.Int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (0 : Int)) m)) (lP)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (q + 1)) ” &&
  “ ((q + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (0 : Int)) m)) ” &&
  “ ((Z.rem (run + (0 : Int)) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((Z.rem (run + (0 : Int)) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hqzero:q=0:=by omega
  have hval:0=RowC (DPA m n (i-1)) (DPQ m n (i-1)) i m q:=by rw [hqzero,RowC,if_pos rfl]
  have hvnonneg:0≤(0:Int):=by omega
  have hrun:Z.rem (run+(0)) m=RowRun m n i (q+1):=by
    rw [rem_nonnegative _ m (by omega),PreH24,hval,←row_run_step m n i q (by omega)]
  rw [hrun]
  have hrunbound:0≤RowRun m n i (q+1) ∧ RowRun m n i (q+1)<m:=run_bounds _ _ _ _ _ (by omega)
  have hnew:∀qq:Int,0≤qq ∧ qq<q+1 → Znth qq (replace_Znth q (RowRun m n i (q+1)) lP) 0=RowP m n i qq:=by
    exact range_after_replace lP q (RowRun m n i (q+1)) 0 (q+1) ⟨by omega,by omega⟩ (by omega) (by omega) (RowP m n i) rfl PreH26 rfl
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth q (RowRun m n i (q+1)) lP)
  simp only [Zlength_replace_Znth]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_14_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_14_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_14_2
  left
  intro n m lA lpow2 lQ lBrow lP i q blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.Int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth q lBrow (0 : Int))) m)) (lP)))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (q + 1)) ” &&
  “ ((q + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (Znth q lBrow (0 : Int))) m)) ” &&
  “ ((Z.rem (run + (Znth q lBrow (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((Z.rem (run + (Znth q lBrow (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hval:Znth q lBrow 0=RowC (DPA m n (i-1)) (DPQ m n (i-1)) i m q:=by
    rw [PreH26 q ⟨by omega,by omega⟩,RowC,if_neg (by omega),if_pos (by omega)]
    rfl
  have hvnonneg:0≤Znth q lBrow 0:=by rw [PreH26 q ⟨by omega,by omega⟩]; exact (brow_bounds _ _ _ _ _ (by omega)).1
  have hrun:Z.rem (run+(Znth q lBrow 0)) m=RowRun m n i (q+1):=by
    rw [rem_nonnegative _ m (by omega),PreH25,hval,←row_run_step m n i q (by omega)]
  rw [hrun]
  have hrunbound:0≤RowRun m n i (q+1) ∧ RowRun m n i (q+1)<m:=run_bounds _ _ _ _ _ (by omega)
  have hnew:∀qq:Int,0≤qq ∧ qq<q+1 → Znth qq (replace_Znth q (RowRun m n i (q+1)) lP) 0=RowP m n i qq:=by
    exact range_after_replace lP q (RowRun m n i (q+1)) 0 (q+1) ⟨by omega,by omega⟩ (by omega) (by omega) (RowP m n i) rfl PreH27 rfl
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth q (RowRun m n i (q+1)) lP)
  simp only [Zlength_replace_Znth]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_14_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_14_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_14_3
  left
  intro n m lA lpow2 lQ lBrow lP i q blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.Int64Array.full P (n + 2) ((@replace_Znth Int) (q) ((Z.rem (run + (Znth i lA (0 : Int))) m)) (lP)))
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (q + 1)) ” &&
  “ ((q + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= (Z.rem (run + (Znth i lA (0 : Int))) m)) ” &&
  “ ((Z.rem (run + (Znth i lA (0 : Int))) m) < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) ((i - 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ ((Z.rem (run + (Znth i lA (0 : Int))) m) = (RowRun (m) (n) (i) ((q + 1)))) ” &&
  “ forall (jj : Int), (((1 <= jj) ∧ (jj < i)) -> (((@Znth Int) (jj) (lBrow_2) ((0 : Int))) = (RowBrow (m) (n) (i) (jj)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq < (q + 1))) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hqi:q=i:=by omega
  have hval:Znth i lA 0=RowC (DPA m n (i-1)) (DPQ m n (i-1)) i m q:=by
    rw [PreH22,hqi,RowC,if_neg (by omega),if_neg (by omega),dpa_step_nth m n i (by omega) (by omega) (by omega)]
  have hvnonneg:0≤Znth i lA 0:=by rw [PreH22]; exact (dpa_nth_bounds m n i i (by omega) (by omega)).1
  have hrun:Z.rem (run+(Znth i lA 0)) m=RowRun m n i (q+1):=by
    rw [rem_nonnegative _ m (by omega),PreH25,hval,←row_run_step m n i q (by omega)]
  rw [hrun]
  have hrunbound:0≤RowRun m n i (q+1) ∧ RowRun m n i (q+1)<m:=run_bounds _ _ _ _ _ (by omega)
  have hnew:∀qq:Int,0≤qq ∧ qq<q+1 → Znth qq (replace_Znth q (RowRun m n i (q+1)) lP) 0=RowP m n i qq:=by
    exact range_after_replace lP q (RowRun m n i (q+1)) 0 (q+1) ⟨by omega,by omega⟩ (by omega) (by omega) (RowP m n i) rfl PreH27 rfl
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth q (RowRun m n i (q+1)) lP)
  simp only [Zlength_replace_Znth]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_15 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_15
  left
  intro n m lA lpow2 lQ lBrow lP i q blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (QPartial (m) (n) (i) ((0 : Int)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hq:q=i+1:=by omega
  subst q
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  rw [qpartial_zero]
  have hpnew:∀qq:Int,0≤qq ∧ qq≤i → Znth qq lP 0=RowP m n i qq:=by
    intro qq hqq
    exact PreH25 qq ⟨by omega,by omega⟩
  entailer! <;> omega

theorem proof_of_solver_entail_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_16 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_16
  left
  intro n m lA lpow2 lQ lBrow lP i t blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (DPQ (m) (n) (i))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have ht:t=i:=by omega
  subst t
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  rw [←qpartial_full m n i (by omega)]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_17 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_17
  left
  intro n m lA lpow2 lQ lBrow lP i t blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  change (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) ((@replace_Znth Int) ((i + t)) ((Z.rem ((Znth (i + t) lQ (0 : Int)) + (Znth t lP (0 : Int))) m)) (lQ)))
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
  ** (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (t + 1)) ” &&
  “ ((t + 1) <= i) ” &&
  “ ((0 : Int) <= blocked) ” &&
  “ (blocked < m) ” &&
  “ ((0 : Int) <= run) ” &&
  “ (run < m) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (i))) ” &&
  “ (lQ_2 = (QPartial (m) (n) (i) ((t + 1)))) ” &&
  “ (blocked = (RowBlocked (m) (n) (i) ((i - 1)))) ” &&
  “ (run = (RowRun (m) (n) (i) ((i + 1)))) ” &&
  “ forall (qq : Int), ((((0 : Int) <= qq) ∧ (qq <= i)) -> (((@Znth Int) (qq) (lP_2) ((0 : Int))) = (RowP (m) (n) (i) (qq)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  have hpval:Znth t lP 0=RowP m n i t:=PreH25 t ⟨by omega,by omega⟩
  have hqb:0≤Znth (i+t) lQ 0:=by rw [PreH22]; exact (qpartial_nth_bounds m n i t (i+t) (by omega) (by omega)).1
  have hpb:0≤Znth t lP 0:=by rw [hpval]; exact (run_bounds _ _ _ _ _ (by omega)).1
  have hv:Z.rem (Znth (i+t) lQ 0+Znth t lP 0) m=(Znth (i+t) lQ 0+RowP m n i t)%m:=by
    rw [rem_nonnegative _ m (by omega),hpval]
  rw [hv]
  have hnew:replace_Znth (i+t) ((Znth (i+t) lQ 0+RowP m n i t)%m) lQ=QPartial m n i (t+1):=by
    rw [PreH22,←qpartial_step m n i t (by omega) (by omega)]
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (replace_Znth (i+t) ((Znth (i+t) lQ 0+RowP m n i t)%m) lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  simp only [Zlength_replace_Znth]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_18 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_18
  left
  intro n m lA lpow2 lQ lBrow lP i blocked run A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lpow2_2 : (List Int), EX lQ_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n + 1))) -> (((@Znth Int) (k) (lpow2_2) ((0 : Int))) = (Pow2Mod (k) (m)))) ” &&
  “ (lA_2 = (DPA (m) (n) (((i + 1) - 1)))) ” &&
  “ (lQ_2 = (DPQ (m) (n) (((i + 1) - 1)))) ”
  &&  (naive_C_Rules.Int64Array.full A (n + 2) lA_2)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2_2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ_2)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow_2)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP_2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  simp only [add_sub_cancel_right]
  entailer! <;> omega

theorem proof_of_solver_entail_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_19 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_goal.solver_entail_wit_19
  left
  intro n m lA lpow2 lQ lBrow lP i A pow2 Q Brow P PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  change (naive_C_Rules.Int64Array.full A (n + 2) lA)
  ** (naive_C_Rules.Int64Array.full pow2 (n + 1) lpow2)
  ** (naive_C_Rules.Int64Array.undef_seg pow2 (n + 1) (n + 2))
  ** (naive_C_Rules.Int64Array.full Q ((2 * n) + 4) lQ)
  ** (naive_C_Rules.Int64Array.full Brow (n + 2) lBrow)
  ** (naive_C_Rules.Int64Array.full P (n + 2) lP)
|--
  EX lA_2 : (List Int), EX lQ_2 : (List Int), EX lpow2_2 : (List Int), EX lBrow_2 : (List Int), EX lP_2 : (List Int), EX cA : (List (Option Int)), EX cQ : (List (Option Int)), EX cpow2 : (List (Option Int)), EX cBrow : (List (Option Int)), EX cP : (List (Option Int)),
  “ (i = (n + 1)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 5000) ” &&
  “ (10 <= m) ” &&
  “ (m <= 1000000000) ” &&
  “ (((@Zlength Int) (lA_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lQ_2)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength Int) (lpow2_2)) = (n + 1)) ” &&
  “ (((@Zlength Int) (lBrow_2)) = (n + 2)) ” &&
  “ (((@Zlength Int) (lP_2)) = (n + 2)) ” &&
  “ (lA_2 = (DPA (m) (n) (n))) ” &&
  “ ((Znth n lA (0 : Int)) = ((@Znth Int) (n) (lA_2) ((0 : Int)))) ” &&
  “ (Spec n m (Znth n lA (0 : Int))) ” &&
  “ (cA = (SomeList (lA_2))) ” &&
  “ (cQ = (SomeList (lQ_2))) ” &&
  “ (cpow2 = (SomeListUndefTail (lpow2_2))) ” &&
  “ (cBrow = (SomeList (lBrow_2))) ” &&
  “ (cP = (SomeList (lP_2))) ” &&
  “ (((@Zlength (Option Int)) (cA)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cQ)) = ((2 * n) + 4)) ” &&
  “ (((@Zlength (Option Int)) (cpow2)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cBrow)) = (n + 2)) ” &&
  “ (((@Zlength (Option Int)) (cP)) = (n + 2)) ”
  &&  (naive_C_Rules.Int64Array.mixed_full A ((@Zlength (Option Int)) (cA)) cA)
  ** (naive_C_Rules.Int64Array.mixed_full Q ((@Zlength (Option Int)) (cQ)) cQ)
  ** (naive_C_Rules.Int64Array.mixed_full pow2 ((@Zlength (Option Int)) (cpow2)) cpow2)
  ** (naive_C_Rules.Int64Array.mixed_full Brow ((@Zlength (Option Int)) (cBrow)) cBrow)
  ** (naive_C_Rules.Int64Array.mixed_full P ((@Zlength (Option Int)) (cP)) cP)
  have hi:i=n+1:=by omega
  simp only [hi,add_sub_cancel_right] at *
  have hs:Spec n m (Znth n lA 0):=by rw [PreH14]; exact dpa_spec m n (by omega) (by omega)
  have hA:Zlength (SomeList lA)=n+2:=by simpa only [SomeList,Zlength,List.length_map] using PreH8
  have hQ:Zlength (SomeList lQ)=2*n+4:=by simpa only [SomeList,Zlength,List.length_map] using PreH10
  have hB:Zlength (SomeList lBrow)=n+2:=by simpa only [SomeList,Zlength,List.length_map] using PreH11
  have hP:Zlength (SomeList lP)=n+2:=by simpa only [SomeList,Zlength,List.length_map] using PreH12
  have hp:Zlength (SomeListUndefTail lpow2)=n+2:=by
    simp only [SomeListUndefTail,SomeList,Zlength,List.length_append,List.length_map,List.length_cons,List.length_nil,Int.ofNat_add]
    change Zlength lpow2+1=n+2
    omega
  sep_apply (naive_C_Rules.Int64Array.full_to_mixed_full A (n+2) lA)
  sep_apply (naive_C_Rules.Int64Array.full_to_mixed_full Q (2*n+4) lQ)
  sep_apply (naive_C_Rules.Int64Array.full_to_mixed_full Brow (n+2) lBrow)
  sep_apply (naive_C_Rules.Int64Array.full_to_mixed_full P (n+2) lP)
  sep_apply (naive_C_Rules.Int64Array.full_to_mixed_full pow2 (n+1) lpow2)
  sep_apply (naive_C_Rules.Int64Array.undef_seg_to_mixed_seg pow2 (n+1) (n+2))
  have htail:((n+2)-(n+1)).toNat=1:=by omega
  simp only [htail,List.replicate_succ,List.replicate_zero]
  sep_apply (naive_C_Rules.Int64Array.mixed_seg_to_mixed_full pow2 (n+1) (n+2) [none])
  sep_apply (naive_C_Rules.Int64Array.mixed_full_merge_to_mixed_full pow2 (n+1) (n+2) (lpow2.map some) [none] ⟨by omega,by omega⟩)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (lP)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (SomeList lA)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (SomeList lQ)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (SomeListUndefTail lpow2)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (SomeList lBrow)
  apply Automation.exp_right_rule (CRules := naive_C_Rules) (SomeList lP)
  rw [hA,hQ,hB,hP,hp]
  unfold SomeListUndefTail SomeList
  entailer!

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_proof_manual
