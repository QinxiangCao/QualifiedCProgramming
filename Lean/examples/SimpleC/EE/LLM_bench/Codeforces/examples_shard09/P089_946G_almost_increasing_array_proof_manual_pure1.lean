import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_range_max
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
local instance cf09p089pure1Context : SacContext := ⟨naive_C_Rules⟩
local instance cf09p089pure1Arch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf09p089pure1Endian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_partial_solve_wit_20_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_20_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_20_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r0" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ (MemberPrefix vals_l nvals (Znth i c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH14 i (by omega)
  have hm := (PreH17.2.1 i (by omega)).1
  rw [←hk] at hm
  have hs := PreH17.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_22_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_22_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_22_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ (MemberPrefix vals_l nvals ((Znth i c_l (0 : Int)) + 1)) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH17 i (by omega)
  have hm := (PreH20.2.1 i (by omega)).2
  rw [←hk] at hm
  have hs := PreH20.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_23_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_23_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_23_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "prev0" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH24 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_24_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_24_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_24_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "viaSame" ) )) # Int |->_)
  ** ((( &( "best_prev" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "d1" ) )) # Int |-> ((-1000000000)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH29 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_25_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_25_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_25_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "viaSame" ) )) # Int |->_)
  ** ((( &( "best_prev" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "d1" ) )) # Int |-> ((-1000000000)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH29 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_26_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_26_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_26_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "viaCross" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "viaSame" ) )) # Int |-> (retval_4))
  ** ((( &( "best_prev" ) )) # Int |-> (retval_4))
  ** ((( &( "d1" ) )) # Int |-> ((-1000000000)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bitX_l (0 : Int))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bitX_l 0 ∧ Znth q bitX_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH33 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_27_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_27_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_27_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "viaCross" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "viaSame" ) )) # Int |-> (retval_4))
  ** ((( &( "best_prev" ) )) # Int |-> (retval_4))
  ** ((( &( "d1" ) )) # Int |-> ((-1000000000)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bitX_l (0 : Int))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bitX_l 0 ∧ Znth q bitX_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH33 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_28_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_28_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_28_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "viaCross" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "viaSame" ) )) # Int |-> (retval_4))
  ** ((( &( "best_prev" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "d1" ) )) # Int |-> ((-1000000000)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bitX_l (0 : Int))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bitX_l 0 ∧ Znth q bitX_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH33 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_29_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_29_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_29_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change ((( &( "viaCross" ) )) # Int |->_)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "viaSame" ) )) # Int |-> (retval_4))
  ** ((( &( "best_prev" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "d1" ) )) # Int |-> ((-1000000000)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bitX_l (0 : Int))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bitX_l 0 ∧ Znth q bitX_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH33 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_40_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_40_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_40_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_3 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  have hmax : RangeMax m0 1 (retval+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH46 q (by omega)
    omega
  rw [←PreH13] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_41_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_41_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_41_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_42_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_42_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_42_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_3 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  have hmax : RangeMax m0 1 (retval+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH46 q (by omega)
    omega
  rw [←PreH13] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_43_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_43_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_43_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_44_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_44_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_44_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "best1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_3 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  have hmax : RangeMax m0 1 (retval+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH46 q (by omega)
    omega
  rw [←PreH13] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_45_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_45_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_45_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_46_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_46_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_46_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "best1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_3 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  have hmax : RangeMax m0 1 (retval+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH46 q (by omega)
    omega
  rw [←PreH13] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_47_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_47_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_47_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_48_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_48_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_48_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_49_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_49_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_49_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_50_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_50_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_50_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_51_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_51_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_51_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_52_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_52_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_52_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_53_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_53_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_53_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_54_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_54_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_54_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_55_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_55_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_55_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_56_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_56_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_56_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_3 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  have hmax : RangeMax m0 1 (retval+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH46 q (by omega)
    omega
  rw [←PreH13] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_57_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_57_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_57_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_58_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_58_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_58_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** ((( &( "r1" ) )) # Int |-> (retval_2))
  ** ((( &( "r0" ) )) # Int |-> (retval))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Ptr |-> (c))
  ** ((( &( "dp0" ) )) # Ptr |-> (dp0))
  ** ((( &( "vals" ) )) # Ptr |-> (vals))
  ** ((( &( "bit0" ) )) # Ptr |-> (bit0))
  ** ((( &( "bit1" ) )) # Ptr |-> (bit1))
  ** ((( &( "bitX" ) )) # Ptr |-> (bitX))
  ** ((( &( "nvals" ) )) # Int |-> (nvals))
  ** ((( &( "uniq" ) )) # Int |-> (uniq))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "best0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "best1" ) )) # Int |-> (best1))
  ** ((( &( "best0_prefix" ) )) # Int |-> (best0_prefix))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_3 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit0_l 0 ∧ Znth q bit0_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH39 q (by omega)
    omega
  have hmax : RangeMax m0 1 (retval+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH46 q (by omega)
    omega
  rw [←PreH13] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual
