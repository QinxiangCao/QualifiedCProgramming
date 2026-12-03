import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_arrays
namespace CF09P089
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem int_shape_split (x n m : Int) (h : 0 ≤ n ∧ n ≤ m) :
    naive_C_Rules.IntArray.full_shape x m |--
      naive_C_Rules.IntArray.full_shape x n ** naive_C_Rules.IntArray.seg_shape x n m := by
  sep_apply (naive_C_Rules.IntArray.full_shape_split_to_seg_shape x n m h)
  sep_apply (naive_C_Rules.IntArray.seg_shape_to_full_shape x 0 n)
  simp only [zero_mul,add_zero,sub_zero]
  entailer!

theorem int_shape_join (x n m : Int) (h : 0 ≤ n ∧ n ≤ m) :
    naive_C_Rules.IntArray.full_shape x n ** naive_C_Rules.IntArray.seg_shape x n m |--
      naive_C_Rules.IntArray.full_shape x m := by
  sep_apply (naive_C_Rules.IntArray.full_shape_to_seg_shape x n)
  sep_apply (naive_C_Rules.IntArray.seg_shape_merge_to_full_shape x 0 n m h)
  simp only [zero_mul,add_zero,sub_zero]
  entailer!

end CF09P089
