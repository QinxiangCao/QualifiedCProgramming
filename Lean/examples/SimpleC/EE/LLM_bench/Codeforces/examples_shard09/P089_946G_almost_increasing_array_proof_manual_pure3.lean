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
local instance cf09p089pure3Context : SacContext := ⟨naive_C_Rules⟩
local instance cf09p089pure3Arch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf09p089pure3Endian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_partial_solve_wit_87_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_87_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_87_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_5 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  have hmax : RangeMax mX 1 (retval_2+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH50 q (by omega)
    omega
  rw [←PreH8] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_88_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_88_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_88_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_4 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  have hmax : RangeMax m1 1 (retval_2+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH50 q (by omega)
    omega
  rw [←PreH12] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_89_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_89_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_89_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ” &&
  “ ((retval_4 + 1) <= 1000000000) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  have hmax : RangeMax m1 1 (retval_2+1) ≤ n := by
    apply range_max_le (by unfold MaxBitNeg; omega)
    intro q hq
    have hh := PreH50 q (by omega)
    omega
  rw [←PreH12] at hmax
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_90_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_90_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_90_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_91_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_91_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_91_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_92_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_92_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_92_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_93_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_93_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_93_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_94_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_94_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_94_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_95_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_95_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_95_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_96_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_96_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_96_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_97_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_97_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_97_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_98_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_98_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_98_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_99_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_99_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_99_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_100_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_100_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_100_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_101_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_101_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_101_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_102_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_102_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_102_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_103_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_103_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_103_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_104_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_104_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_104_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_105_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_105_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_105_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_106_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_106_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_106_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_107_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_107_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_107_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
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
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bit1_l (0 : Int))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bit1_l 0 ∧ Znth q bit1_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH43 q (by omega)
    omega
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_109_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_109_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_109_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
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
  “ (MemberPrefix vals_l nvals (Znth (i - 1) c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH43 (i-1) (by omega)
  have hm := (PreH46.2.1 (i-1) (by omega)).1
  rw [←hk] at hm
  have hs := PreH46.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_112_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_112_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_112_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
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
  “ (MemberPrefix vals_l nvals (Znth (i - 1) c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH43 (i-1) (by omega)
  have hm := (PreH46.2.1 (i-1) (by omega)).1
  rw [←hk] at hm
  have hs := PreH46.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_115_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_115_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_115_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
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
  “ (MemberPrefix vals_l nvals (Znth (i - 1) c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH43 (i-1) (by omega)
  have hm := (PreH46.2.1 (i-1) (by omega)).1
  rw [←hk] at hm
  have hs := PreH46.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_118_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_118_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_118_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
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
  “ (MemberPrefix vals_l nvals (Znth (i - 1) c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH43 (i-1) (by omega)
  have hm := (PreH46.2.1 (i-1) (by omega)).1
  rw [←hk] at hm
  have hs := PreH46.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_121_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_121_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_121_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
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
  “ (MemberPrefix vals_l nvals (Znth (i - 1) c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH43 (i-1) (by omega)
  have hm := (PreH46.2.1 (i-1) (by omega)).1
  rw [←hk] at hm
  have hs := PreH46.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_124_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_124_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_124_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_4 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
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
  “ (MemberPrefix vals_l nvals (Znth (i - 1) c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH43 (i-1) (by omega)
  have hm := (PreH46.2.1 (i-1) (by omega)).1
  rw [←hk] at hm
  have hs := PreH46.1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_127_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_127_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_127_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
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
  “ (MemberPrefix vals_l nvals (Znth (i - 1) c_l (0 : Int))) ” &&
  “ (StrictIncPrefix vals_l nvals) ”
  have hk := PreH43 (i-1) (by omega)
  have hm := (PreH46.2.1 (i-1) (by omega)).1
  rw [←hk] at hm
  have hs := PreH46.1
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual
