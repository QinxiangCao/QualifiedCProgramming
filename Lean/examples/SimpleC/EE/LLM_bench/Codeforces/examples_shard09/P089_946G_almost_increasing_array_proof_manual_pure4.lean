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
local instance cf09p089pure4Context : SacContext := ⟨naive_C_Rules⟩
local instance cf09p089pure4Arch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf09p089pure4Endian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_partial_solve_wit_130_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_130_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_130_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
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

theorem proof_of_solver_partial_solve_wit_133_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_133_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_133_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_136_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_136_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_136_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_139_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_139_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_139_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_142_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_142_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_142_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_145_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_145_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_145_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_148_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_148_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_148_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_151_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_151_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_151_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_154_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_154_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_154_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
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

theorem proof_of_solver_partial_solve_wit_157_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_157_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_157_pure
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_160_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_160_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_160_pure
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_163_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_163_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_163_pure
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_166_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_166_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_166_pure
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_169_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_169_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_169_pure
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_172_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_172_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_172_pure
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_175_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_175_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_175_pure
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_178_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_178_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_178_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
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
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_181_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_181_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_181_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_184_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_184_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_184_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_187_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_187_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_187_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_190_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_190_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_190_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_193_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_193_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_193_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_196_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_196_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_196_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_199_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_199_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_199_pure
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_202_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_202_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_202_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> (((0 : Int) + 1)))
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
  ** ((( &( "best0" ) )) # Int |-> (best0))
  ** ((( &( "best1" ) )) # Int |-> (best1))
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

theorem proof_of_solver_partial_solve_wit_204_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_204_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_204_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bitX_l (0 : Int))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int)) <= 1000000000) ” &&
  “ ((-1000000000) <= (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bitX_l 0 ∧ Znth q bitX_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH50 q (by omega)
    omega
  have hp := PreH59 (i-1) (by omega)
  have he : Znth (i-1) (replace_Znth i (retval_3+1) dp0_l) 0=Znth (i-1) dp0_l 0 :=
    Znth_replace_Znth_Diff 0 dp0_l i (i-1) (retval_3+1) (by omega) (by omega) (by omega)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_205_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_205_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_205_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> (((0 : Int) + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bitX_l (0 : Int))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int)) <= 1000000000) ” &&
  “ ((-1000000000) <= (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bitX_l 0 ∧ Znth q bitX_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH50 q (by omega)
    omega
  have hp := PreH59 (i-1) (by omega)
  have he : Znth (i-1) (replace_Znth i (0+1) dp0_l) 0=Znth (i-1) dp0_l 0 :=
    Znth_replace_Znth_Diff 0 dp0_l i (i-1) (0+1) (by omega) (by omega) (by omega)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_partial_solve_wit_206_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_206_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_partial_solve_wit_206_pure
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** ((( &( "d1" ) )) # Int |-> ((retval_5 + 1)))
  ** ((( &( "d0" ) )) # Int |-> ((retval_3 + 1)))
  ** ((( &( "prev0" ) )) # Int |-> (retval_3))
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
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (uniq + 1))) -> (((-1000000000) <= (Znth k bitX_l (0 : Int))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int)) <= 1000000000) ” &&
  “ ((-1000000000) <= (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ”
  have hbits : ∀ q, 0 ≤ q ∧ q < uniq+1 → -1000000000 ≤ Znth q bitX_l 0 ∧ Znth q bitX_l 0 ≤ 1000000000 := by
    intro q hq
    have hh := PreH50 q (by omega)
    omega
  have hp := PreH59 (i-1) (by omega)
  have he : Znth (i-1) (replace_Znth i (retval_3+1) dp0_l) 0=Znth (i-1) dp0_l 0 :=
    Znth_replace_Znth_Diff 0 dp0_l i (i-1) (retval_3+1) (by omega) (by omega) (by omega)
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual
