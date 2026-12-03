import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_contract
namespace CF09P082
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

theorem seg_shape_values (x lo hi:Int) : naive_C_Rules.Int64Array.seg_shape x lo hi |--
    EX L : List Int,naive_C_Rules.Int64Array.seg x lo hi L :=
  shape_values_rec naive_C_Rules.Int64Array.elementStore.storeA (hi-lo).toNat x lo hi

theorem prefix_shape_full (x cut n:Int) (xs:List Int) (hc:0≤cut ∧ cut≤n) (hlen:Zlength xs=cut) :
    naive_C_Rules.Int64Array.seg x 0 cut xs ** naive_C_Rules.Int64Array.seg_shape x cut n |--
      EX values:List Int, “ (Zlength values=n) ” && “ (sublist 0 cut values=xs) ” &&
        naive_C_Rules.Int64Array.full x n values := by
  sep_apply (seg_shape_values x cut n)
  Intros tail
  prop_apply (naive_C_Rules.Int64Array.seg_Zlength x cut n tail)
  pureIntros
  sep_apply (naive_C_Rules.Int64Array.seg_merge_to_full x 0 cut n xs tail hc)
  simp only [zero_mul,add_zero,sub_zero]
  Exists (xs++tail)
  have hs:sublist 0 cut (xs++tail)=xs:=by rw [←hlen]; exact sublist_app_exact1 xs tail
  have hl:Zlength (xs++tail)=n:=by rw [Zlength_app]; omega
  entailer!

theorem full_prefix_shape (x cut n:Int) (xs:List Int) (hc:0≤cut ∧ cut≤n) :
    naive_C_Rules.Int64Array.full x n xs |--
      naive_C_Rules.Int64Array.seg x 0 cut (sublist 0 cut xs) ** naive_C_Rules.Int64Array.seg_shape x cut n := by
  sep_apply (naive_C_Rules.Int64Array.full_split_to_seg x cut n xs hc)
  sep_apply (naive_C_Rules.Int64Array.seg_to_seg_shape x cut n (sublist cut n xs))
  entailer!

theorem prefix_shape_forget (x cut n:Int) (xs:List Int) (hc:0≤cut ∧ cut≤n) :
    naive_C_Rules.Int64Array.seg x 0 cut xs ** naive_C_Rules.Int64Array.seg_shape x cut n |--
      naive_C_Rules.Int64Array.full_shape x n := by
  sep_apply (naive_C_Rules.Int64Array.seg_to_seg_shape x 0 cut xs)
  sep_apply (naive_C_Rules.Int64Array.seg_shape_merge_to_full_shape x 0 cut n hc)
  simp only [zero_mul,add_zero,sub_zero]
  entailer!

theorem prefix_append_write {xs pre:List Int} {cut v:Int}
    (hc:0≤cut ∧ cut<Zlength xs) (he:sublist 0 cut xs=pre) :
    sublist 0 (cut+1) (replace_Znth cut v xs)=pre++[v] := by
  have hl:Zlength (replace_Znth cut v xs)=Zlength xs:=Zlength_replace_Znth (l:=xs) cut v
  rw [slice_snoc ⟨by omega,hc.1⟩ (by omega),Znth_replace_Znth_Same 0 xs cut v hc]
  congr 1
  rw [←he]
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨?_,?_⟩
  · change Zlength (sublist 0 cut (replace_Znth cut v xs))=Zlength (sublist 0 cut xs)
    rw [slice_length (replace_Znth cut v xs) ⟨by omega,hc.1⟩ (by omega),slice_length xs ⟨by omega,hc.1⟩ (by omega)]
  · intro q hq
    change 0≤q ∧ q<Zlength (sublist 0 cut (replace_Znth cut v xs)) at hq
    change Znth q (sublist 0 cut (replace_Znth cut v xs)) 0=Znth q (sublist 0 cut xs) 0
    have hlen:=slice_length (replace_Znth cut v xs) (lo:=0) (hi:=cut) ⟨by omega,hc.1⟩ (by omega)
    rw [Znth_sublist 0 0 q cut (replace_Znth cut v xs) (by omega) (by omega),
      Znth_sublist 0 0 q cut xs (by omega) (by omega),add_zero]
    exact Znth_replace_Znth_Diff 0 xs cut q v hc ⟨by omega,by omega⟩ (by omega)
end
end CF09P082
