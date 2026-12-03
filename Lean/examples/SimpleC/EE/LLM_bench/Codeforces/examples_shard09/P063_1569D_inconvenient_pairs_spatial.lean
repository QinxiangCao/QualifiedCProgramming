import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib
namespace CF09P063
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxHeartbeats 300000
noncomputable section

theorem shape_has_values_nat (x:Int) (n:Nat) : ∀lo hi:Int,hi-lo=(n:Int) →
    (naive_C_Rules.IntArray.seg_shape x lo hi |-- EX values:List Int,naive_C_Rules.IntArray.seg x lo hi values) := by
  induction n with
  | zero =>
    intro lo hi he
    have he':hi=lo:=by omega
    rw [he']
    apply Automation.exp_right_rule (CRules:=naive_C_Rules) ([]:List Int)
    sep_apply ((naive_C_Rules.IntArray.seg_shape_empty x lo).1)
    sep_apply_right ((naive_C_Rules.IntArray.seg_empty x lo lo).2)
    entailer!
  | succ n ih =>
    intro lo hi he
    sep_apply ((naive_C_Rules.IntArray.seg_shape_unfold x lo hi (by omega)).1)
    Intros a
    sep_apply (ih (lo+1) hi (by omega))
    Intros values
    apply Automation.exp_right_rule (CRules:=naive_C_Rules) (a::values)
    sep_apply_right ((naive_C_Rules.IntArray.seg_unfold x lo hi values a).2)
    entailer!

theorem shape_has_values (x lo hi:Int) (hh:lo≤hi) :
    naive_C_Rules.IntArray.seg_shape x lo hi |-- EX values:List Int,naive_C_Rules.IntArray.seg x lo hi values :=
  shape_has_values_nat x (hi-lo).toNat lo hi (by omega)

theorem append_stored_prefix (x n cap value:Int) (pref tail:List Int)
    (hn:0≤n ∧ n<cap) (ht:Zlength tail=cap-n) :
    naive_C_Rules.IntArray.full x n pref ** naive_C_Rules.IntArray.seg x n cap (replace_Znth 0 value tail) |--
      naive_C_Rules.IntArray.full x (n+1) (pref++[value]) ** naive_C_Rules.IntArray.seg x (n+1) cap tail.tail := by
  cases tail with
  | nil => change (0:Int)=cap-n at ht; omega
  | cons old rest =>
    change naive_C_Rules.IntArray.full x n pref ** naive_C_Rules.IntArray.seg x n cap (value::rest) |--
      naive_C_Rules.IntArray.full x (n+1) (pref++[value]) ** naive_C_Rules.IntArray.seg x (n+1) cap rest
    sep_apply ((naive_C_Rules.IntArray.seg_unfold x n cap rest value).1)
    sep_apply (naive_C_Rules.IntArray.seg_single x n value)
    sep_apply (naive_C_Rules.IntArray.full_to_seg x n pref)
    sep_apply (naive_C_Rules.IntArray.seg_merge_to_full x 0 n (n+1) pref [value] ⟨hn.1,by omega⟩)
    simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
    entailer!

theorem tail_length {tail:List Int} {n:Int} (hn:0<n) (ht:Zlength tail=n) : Zlength tail.tail=n-1 := by
  cases tail with
  | nil => change (0:Int)=n at ht; omega
  | cons a rest =>
    rw [Zlength_cons] at ht
    change Zlength rest=n-1
    omega

theorem discard_split_shape (x n cap:Int) (pref tail:List Int) (hn:0≤n ∧ n≤cap) :
    naive_C_Rules.IntArray.full x n pref ** naive_C_Rules.IntArray.seg x n cap tail |--
      naive_C_Rules.IntArray.full_shape x cap := by
  sep_apply (naive_C_Rules.IntArray.full_to_seg x n pref)
  sep_apply (naive_C_Rules.IntArray.seg_merge_to_full x 0 n cap pref tail hn)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  exact naive_C_Rules.IntArray.full_to_full_shape x cap (pref++tail)
end
end CF09P063
