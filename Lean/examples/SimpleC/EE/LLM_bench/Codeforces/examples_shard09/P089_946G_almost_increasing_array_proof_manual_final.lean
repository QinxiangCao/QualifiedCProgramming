import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_frame
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_optimality
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_compressed
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_arrays
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_storage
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
local instance cf09p089FinalContext : SacContext := ⟨naive_C_Rules⟩
local instance cf09p089FinalArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf09p089FinalEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_1
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ (Spec values (n - best0)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full_shape c n)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have he : i=n := by omega
  subst i
  have hs : Spec values (n-best0) := solver_spec PreH6 PreH4 PreH28 PreH33 PreH34 PreH35 (by omega)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape c n c_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape dp0 n dp0_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape vals (2*n) vals_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit0 (nvals+1) bit0_l)
  sep_apply (int_shape_join bit0 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit1 (nvals+1) bit1_l)
  sep_apply (int_shape_join bit1 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bitX (nvals+1) bitX_l)
  sep_apply (int_shape_join bitX (nvals+1) (2*n+1) (by omega))
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_2
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ (Spec values (n - best0)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full_shape c n)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have he : i=n := by omega
  subst i
  have hs : Spec values (n-best0) := solver_spec PreH6 PreH4 PreH28 PreH33 PreH34 PreH35 (by omega)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape c n c_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape dp0 n dp0_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape vals (2*n) vals_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit0 (nvals+1) bit0_l)
  sep_apply (int_shape_join bit0 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit1 (nvals+1) bit1_l)
  sep_apply (int_shape_join bit1 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bitX (nvals+1) bitX_l)
  sep_apply (int_shape_join bitX (nvals+1) (2*n+1) (by omega))
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_3
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ (Spec values ((n - 1) - best0_prefix)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full_shape c n)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have he : i=n := by omega
  subst i
  have hs : Spec values (n-1-best0_prefix) := solver_spec PreH6 PreH4 PreH28 PreH33 PreH34 PreH35 (by omega)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape c n c_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape dp0 n dp0_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape vals (2*n) vals_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit0 (nvals+1) bit0_l)
  sep_apply (int_shape_join bit0 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit1 (nvals+1) bit1_l)
  sep_apply (int_shape_join bit1 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bitX (nvals+1) bitX_l)
  sep_apply (int_shape_join bitX (nvals+1) (2*n+1) (by omega))
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_return_wit_4
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  “ (Spec values ((n - 1) - best1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full_shape c n)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have he : i=n := by omega
  subst i
  have hs : Spec values (n-1-best1) := solver_spec PreH6 PreH4 PreH28 PreH33 PreH34 PreH35 (by omega)
  sep_apply (naive_C_Rules.Int64Array.full_to_full_shape c n c_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape dp0 n dp0_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape vals (2*n) vals_l)
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit0 (nvals+1) bit0_l)
  sep_apply (int_shape_join bit0 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bit1 (nvals+1) bit1_l)
  sep_apply (int_shape_join bit1 (nvals+1) (2*n+1) (by omega))
  sep_apply (naive_C_Rules.IntArray.full_to_full_shape bitX (nvals+1) bitX_l)
  sep_apply (int_shape_join bitX (nvals+1) (2*n+1) (by omega))
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual
