import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_safety
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_dp_base
namespace CF09P080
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

theorem shape_values_raw (x n : Int) :
    naive_C_Rules.Int64Array.full_shape x n |-- EX L : List Int,naive_C_Rules.Int64Array.full x n L :=
  shape_values_rec naive_C_Rules.Int64Array.elementStore.storeA n.toNat x 0 n

theorem shape_values (x n:Int) : naive_C_Rules.Int64Array.full_shape x n |--
    EX L : List Int, “ (Zlength L=n) ” && naive_C_Rules.Int64Array.full x n L := by
  intro heap hh
  obtain ⟨L,hL⟩:=shape_values_raw x n heap hh
  exact ⟨L,naive_C_Rules.Int64Array.full_Zlength x n L heap hL,hL⟩

theorem signed_small (x:Int) (hx:0≤x ∧ x≤128) : signed_last_nbits x 32=x := by
  apply signed_last_nbits_eq x 32 (by decide)
  change -2147483648≤x ∧ x<2147483648
  omega

theorem replace_twice (values:List Int) (idx first second:Int) (hi:0≤idx ∧ idx<Zlength values) :
    replace_Znth idx second (replace_Znth idx first values)=replace_Znth idx second values := by
  apply list_nth_ext _ _ 0 (by simp only [Zlength_replace_Znth])
  intro q hq
  simp only [Zlength_replace_Znth] at hq
  have hl:=Zlength_replace_Znth (l:=values) idx first
  by_cases he:q=idx
  · subst q
    rw [Znth_replace_Znth_Same _ _ _ _ (by omega),Znth_replace_Znth_Same _ _ _ _ hi]
  · rw [Znth_replace_Znth_Diff _ _ _ _ _ (by omega) (by omega) (Ne.symm he),
      Znth_replace_Znth_Diff _ _ _ _ _ hi hq (Ne.symm he),
      Znth_replace_Znth_Diff _ _ _ _ _ hi hq (Ne.symm he)]

theorem replace_bounds {values:List Int} {cut idx value lo hi:Int}
    (hc:cut≤Zlength values) (hx:0≤idx ∧ idx<cut) (hv:lo≤value ∧ value≤hi)
    (hb:∀q:Int,0≤q ∧ q<cut → lo≤Znth q values 0 ∧ Znth q values 0≤hi) :
    ∀q:Int,0≤q ∧ q<cut → lo≤Znth q (replace_Znth idx value values) 0 ∧ Znth q (replace_Znth idx value values) 0≤hi := by
  intro q hq
  by_cases he:q=idx
  · subst q; rw [Znth_replace_Znth_Same _ _ _ _ (by omega)]; exact hv
  · rw [Znth_replace_Znth_Diff _ _ _ _ _ (by omega) (by omega) (Ne.symm he)]; exact hb q hq

theorem initial_bounds {values:List Int} {cut:Int} (hc:cut≤Zlength values) (hpos:0<cut)
    (hall:AllTeamNegInf (sublist 0 cut values)) :
    ∀q:Int,0≤q ∧ q<cut → -1152921504606846976≤Znth q (replace_Znth 0 0 values) 0 ∧
      Znth q (replace_Znth 0 0 values) 0≤100000000000000 := by
  apply replace_bounds hc (by omega) (by omega)
  intro q hq
  rw [allneg_nth values cut q 0 hq hc hall]
  decide
end
end CF09P080
