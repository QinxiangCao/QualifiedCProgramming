import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_initial
namespace CF09P089
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
noncomputable section
theorem shape_values_rec (storeA : Int  →  Int  →  Int  →  naive_C_Rules.expr)
    (count : Nat) (x lo hi : Int) :
    naive_C_Rules.store_undef_array_rec (fun p i=>naive_C_Rules.exp Int (fun a=>storeA p i a)) x lo hi count
      |-- EX L : List Int, naive_C_Rules.store_array_rec storeA x lo hi L := by
  induction count generalizing lo with
  | zero =>
    intro heap hh
    exact ⟨[],hh.1,rfl,hh.2⟩
  | succ count ih =>
    intro heap hh
    obtain ⟨h1,h2,hj,⟨a,ha⟩,ht⟩:=hh
    obtain ⟨L,hL⟩:=ih (lo+1) h2 ht
    exact ⟨a::L,h1,h2,hj,ha,hL⟩

theorem shape_values32_raw (x n : Int) :
    naive_C_Rules.IntArray.full_shape x n |-- EX L : List Int,naive_C_Rules.IntArray.full x n L :=
  shape_values_rec naive_C_Rules.IntArray.elementStore.storeA n.toNat x 0 n

theorem shape_values32 (x n:Int) : naive_C_Rules.IntArray.full_shape x n |--
    EX L : List Int, “ (Zlength L=n) ” && naive_C_Rules.IntArray.full x n L := by
  intro heap hh
  obtain ⟨L,hL⟩:=shape_values32_raw x n heap hh
  exact ⟨L,naive_C_Rules.IntArray.full_Zlength x n L heap hL,hL⟩

theorem shape_values64_raw (x n : Int) :
    naive_C_Rules.Int64Array.full_shape x n |-- EX L : List Int,naive_C_Rules.Int64Array.full x n L :=
  shape_values_rec naive_C_Rules.Int64Array.elementStore.storeA n.toNat x 0 n

theorem shape_values64 (x n:Int) : naive_C_Rules.Int64Array.full_shape x n |--
    EX L : List Int, “ (Zlength L=n) ” && naive_C_Rules.Int64Array.full x n L := by
  intro heap hh
  obtain ⟨L,hL⟩:=shape_values64_raw x n heap hh
  exact ⟨L,naive_C_Rules.Int64Array.full_Zlength x n L heap hL,hL⟩


end
end CF09P089
