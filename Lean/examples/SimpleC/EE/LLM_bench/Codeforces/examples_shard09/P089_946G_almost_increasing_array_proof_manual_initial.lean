import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_frame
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
local instance cf09p089InitialContext : SacContext := ⟨naive_C_Rules⟩
local instance cf09p089InitialArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf09p089InitialEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_1
  left
  intro values a n c dp0 vals bit0 bit1 bitX PreH1 PreH2 PreH3 PreH4
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full_shape c n)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (c_l)) = n) ” &&
  “ (KeyPrefix values c_l (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> (((1 - n) <= (Znth k c_l (0 : Int))) ∧ ((Znth k c_l (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  sep_apply (shape_values64 c n)
  Intros cl
  pureIntros
  have hk : KeyPrefix values cl 0 := key_zero _ _
  have hb : ∀ q : Int, 0 ≤ q ∧ q < 0 → 1-n ≤ Znth q cl 0 ∧ Znth q cl 0 ≤ 1000000000 := by intro q hq; omega
  Exists cl
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_2
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  change (naive_C_Rules.Int64Array.full c n ((@replace_Znth Int) (i) (((Znth i values (0 : Int)) - i)) (c_l)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  let v := Znth i values 0-i
  have hl := Zlength_replace_Znth (l:=c_l) i v
  have hread := replace_prefix_read (xs:=c_l) (v:=v) (show 0 ≤ i ∧ i < Zlength c_l by omega)
  have hk := keyprefix_step PreH6 PreH9 (show Znth i (replace_Znth i v c_l) 0=KeyAt values i from Znth_replace_Znth_Same 0 c_l i v (by omega)) hread
  have hv := PreH5 i (by omega)
  have hb := prefix_bounds_write (xs:=c_l) (v:=v) (show 0 ≤ i ∧ i < Zlength c_l by omega) PreH10 (show 1-n ≤ v ∧ v ≤ 1000000000 by dsimp only [v]; omega)
  Exists (replace_Znth i v c_l)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_3
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape vals (2 * n))
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (2 * (0 : Int))) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (ValsRawPrefix values vals_l (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * (0 : Int)))) -> (((-2000000000) <= (Znth k vals_l (0 : Int))) ∧ ((Znth k vals_l (0 : Int)) <= 2000000000))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have he : i=n := by omega
  subst i
  sep_apply (shape_values32 vals (2*n))
  Intros vl
  pureIntros
  have hv : ValsRawPrefix values vl 0 := valsraw_zero _ _
  have hb : ∀ q : Int, 0 ≤ q ∧ q < 2*0 → -2000000000 ≤ Znth q vl 0 ∧ Znth q vl 0 ≤ 2000000000 := by intro q hq; omega
  Exists c_l vl
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_4
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l i nvals PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full vals (2 * n) ((@replace_Znth Int) ((nvals + 1)) (((Znth i c_l (0 : Int)) + 1)) (((@replace_Znth Int) (nvals) ((Znth i c_l (0 : Int))) (vals_l)))))
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((nvals + 1) + 1) = (2 * (i + 1))) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (ValsRawPrefix values vals_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * (i + 1)))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  let v := Znth i c_l 0
  let vl0 := replace_Znth nvals v vals_l
  let vl := replace_Znth (nvals+1) (v+1) vl0
  have hl0 : Zlength vl0=Zlength vals_l := Zlength_replace_Znth _ _ _
  have hl : Zlength vl=Zlength vals_l := (Zlength_replace_Znth (l:=vl0) _ _).trans hl0
  have he0 : Znth nvals vl 0=v := by
    rw [Znth_replace_Znth_Diff 0 vl0 (nvals+1) nvals (v+1) (by omega) (by omega) (by omega)]
    exact Znth_replace_Znth_Same 0 vals_l nvals v (by omega)
  have he1 : Znth (nvals+1) vl 0=v+1 := Znth_replace_Znth_Same 0 vl0 (nvals+1) (v+1) (by omega)
  have hread : ∀ j, 0 ≤ j ∧ j < 2*i → Znth j vl 0=Znth j vals_l 0 := by
    intro j hj
    rw [Znth_replace_Znth_Diff 0 vl0 (nvals+1) j (v+1) (by omega) (by omega) (by omega)]
    exact Znth_replace_Znth_Diff 0 vals_l nvals j v (by omega) (by omega) (by omega)
  have hkey := PreH11 i (by omega)
  have hv : v=KeyAt values i := hkey
  have hk := valsraw_step PreH6 PreH13 (by rw [←PreH8,he0,hv]) (by rw [←PreH8,he1,hv]) hread
  have hvb := PreH12 i (by omega)
  have hb : ∀ j, 0 ≤ j ∧ j < 2*(i+1) → -2000000000 ≤ Znth j vl 0 ∧ Znth j vl 0 ≤ 2000000000 := by
    intro j hj
    by_cases h0 : j=nvals
    · rw [h0,he0]; dsimp only [v]; omega
    · by_cases h1 : j=nvals+1
      · rw [h1,he1]; dsimp only [v]; omega
      · rw [hread j (by omega)]; exact PreH14 j (by omega)
  Exists c_l vl
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_5
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l i nvals PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = (2 * n)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (ValsRawPrefix values vals_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have he : i=n := by omega
  subst i
  Exists c_l vals_l
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_6
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l nvals l1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.IntArray.full vals nvals l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX raw_l : (List Int), EX sorted_l : (List Int), EX cur_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = (2 * n)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (raw_l)) = (2 * n)) ” &&
  “ (((@Zlength Int) (sorted_l)) = (2 * n)) ” &&
  “ (((@Zlength Int) (cur_l)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (ValsRawPrefix values raw_l n) ” &&
  “ (Permutation raw_l sorted_l) ” &&
  “ (mono_nondec sorted_l) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k sorted_l (0 : Int))) ∧ ((Znth k sorted_l (0 : Int)) <= 2000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k cur_l (0 : Int))) ∧ ((Znth k cur_l (0 : Int)) <= 2000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * n)) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < (2 * n))) -> ((Znth p cur_l (0 : Int)) = (Znth p sorted_l (0 : Int)))) ” &&
  “ (DedupState sorted_l cur_l (0 : Int) (0 : Int)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) cur_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have hl := perm_length PreH1
  have hb : ∀ q, 0 ≤ q ∧ q < 2*n → -2000000000 ≤ Znth q l1 0 ∧ Znth q l1 0 ≤ 2000000000 := by
    intro q hq
    exact perm_bounds PreH1 (fun j hj => PreH13 j (by omega)) q (by omega)
  have hd := dedup_initial l1
  have ht : ∀ q, 0 ≤ q ∧ q < 2*n → Znth q l1 0=Znth q l1 0 := by intros; rfl
  have he := PreH7
  rw [he]
  Exists c_l vals_l l1 l1
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_7_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_7_1
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l raw_l sorted_l cur_l nvals uniq i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  change (naive_C_Rules.IntArray.full vals (2 * n) ((@replace_Znth Int) (uniq) ((Znth i cur_l (0 : Int))) (cur_l)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX raw_l_2 : (List Int), EX sorted_l_2 : (List Int), EX cur_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = (2 * n)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (raw_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (sorted_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (cur_l_2)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (ValsRawPrefix values raw_l_2 n) ” &&
  “ (Permutation raw_l_2 sorted_l_2) ” &&
  “ (mono_nondec sorted_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k sorted_l_2 (0 : Int))) ∧ ((Znth k sorted_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k cur_l_2 (0 : Int))) ∧ ((Znth k cur_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ ((0 : Int) <= (uniq + 1)) ” &&
  “ ((uniq + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= (2 * n)) ” &&
  “ forall (p : Int), ((((uniq + 1) <= p) ∧ (p < (2 * n))) -> ((Znth p cur_l_2 (0 : Int)) = (Znth p sorted_l_2 (0 : Int)))) ” &&
  “ (DedupState sorted_l_2 cur_l_2 (uniq + 1) (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) cur_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have hd := dedup_keep (show 0 ≤ uniq ∧ uniq ≤ i by omega) (show i < Zlength sorted_l by omega) (show Zlength cur_l=Zlength sorted_l by omega) PreH16 (fun q hq => PreH22 q (by omega)) PreH23 (Or.inl PreH1)
  have hl := Zlength_replace_Znth (l:=cur_l) uniq (Znth i cur_l 0)
  have hv := PreH18 i (by omega)
  have hb : ∀ q, 0 ≤ q ∧ q < 2*n → -2000000000 ≤ Znth q (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 ∧ Znth q (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 ≤ 2000000000 := by
    intro q hq
    exact replace_bounds (fun j hj => PreH18 j (by omega)) (show 0 ≤ uniq ∧ uniq < Zlength cur_l by omega) hv q (by omega)
  have ht : ∀ q, uniq+1 ≤ q ∧ q < 2*n → Znth q (replace_Znth uniq (Znth i cur_l 0) cur_l) 0=Znth q sorted_l 0 := by
    intro q hq
    rw [Znth_replace_Znth_Diff 0 cur_l uniq q (Znth i cur_l 0) (by omega) (by omega) (by omega)]
    exact PreH22 q (by omega)
  Exists c_l raw_l sorted_l (replace_Znth uniq (Znth i cur_l 0) cur_l)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_7_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_7_2
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l raw_l sorted_l cur_l nvals uniq i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.IntArray.full vals (2 * n) ((@replace_Znth Int) (uniq) ((Znth i cur_l (0 : Int))) (cur_l)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX raw_l_2 : (List Int), EX sorted_l_2 : (List Int), EX cur_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = (2 * n)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (raw_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (sorted_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (cur_l_2)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (ValsRawPrefix values raw_l_2 n) ” &&
  “ (Permutation raw_l_2 sorted_l_2) ” &&
  “ (mono_nondec sorted_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k sorted_l_2 (0 : Int))) ∧ ((Znth k sorted_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k cur_l_2 (0 : Int))) ∧ ((Znth k cur_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ ((0 : Int) <= (uniq + 1)) ” &&
  “ ((uniq + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= (2 * n)) ” &&
  “ forall (p : Int), ((((uniq + 1) <= p) ∧ (p < (2 * n))) -> ((Znth p cur_l_2 (0 : Int)) = (Znth p sorted_l_2 (0 : Int)))) ” &&
  “ (DedupState sorted_l_2 cur_l_2 (uniq + 1) (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) cur_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have hd := dedup_keep (show 0 ≤ uniq ∧ uniq ≤ i by omega) (show i < Zlength sorted_l by omega) (show Zlength cur_l=Zlength sorted_l by omega) PreH17 (fun q hq => PreH23 q (by omega)) PreH24 (Or.inr PreH1)
  have hl := Zlength_replace_Znth (l:=cur_l) uniq (Znth i cur_l 0)
  have hv := PreH19 i (by omega)
  have hb : ∀ q, 0 ≤ q ∧ q < 2*n → -2000000000 ≤ Znth q (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 ∧ Znth q (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 ≤ 2000000000 := by
    intro q hq
    exact replace_bounds (fun j hj => PreH19 j (by omega)) (show 0 ≤ uniq ∧ uniq < Zlength cur_l by omega) hv q (by omega)
  have ht : ∀ q, uniq+1 ≤ q ∧ q < 2*n → Znth q (replace_Znth uniq (Znth i cur_l 0) cur_l) 0=Znth q sorted_l 0 := by
    intro q hq
    rw [Znth_replace_Znth_Diff 0 cur_l uniq q (Znth i cur_l 0) (by omega) (by omega) (by omega)]
    exact PreH23 q (by omega)
  Exists c_l raw_l sorted_l (replace_Znth uniq (Znth i cur_l 0) cur_l)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_7_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_7_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_7_3
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l raw_l sorted_l cur_l nvals uniq i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  change (naive_C_Rules.IntArray.full vals (2 * n) cur_l)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX raw_l_2 : (List Int), EX sorted_l_2 : (List Int), EX cur_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = (2 * n)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (raw_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (sorted_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (cur_l_2)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (ValsRawPrefix values raw_l_2 n) ” &&
  “ (Permutation raw_l_2 sorted_l_2) ” &&
  “ (mono_nondec sorted_l_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k sorted_l_2 (0 : Int))) ∧ ((Znth k sorted_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k cur_l_2 (0 : Int))) ∧ ((Znth k cur_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ ((0 : Int) <= uniq) ” &&
  “ (uniq <= (i + 1)) ” &&
  “ ((i + 1) <= (2 * n)) ” &&
  “ forall (p : Int), (((uniq <= p) ∧ (p < (2 * n))) -> ((Znth p cur_l_2 (0 : Int)) = (Znth p sorted_l_2 (0 : Int)))) ” &&
  “ (DedupState sorted_l_2 cur_l_2 uniq (i + 1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) cur_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
  have hd := dedup_skip (show 0 ≤ uniq ∧ uniq ≤ i by omega) (show 0 < i ∧ i < Zlength sorted_l by omega) (show Zlength cur_l=Zlength sorted_l by omega) (fun q hq => PreH23 q (by omega)) PreH24 PreH1
  Exists c_l raw_l sorted_l cur_l
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_8
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l raw_l sorted_l cur_l nvals uniq i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) cur_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full_shape bit0 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bit1 ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full_shape bitX ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l : (List Int), EX bit0_l : (List Int), EX bit1_l : (List Int), EX bitX_l : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (uniq = uniq) ” &&
  “ (1 <= uniq) ” &&
  “ (uniq <= (2 * n)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l (0 : Int))) ∧ ((Znth k vals_l (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l uniq) ” &&
  “ (((@Zlength Int) (bit0_l)) = (uniq + 1)) ” &&
  “ (((@Zlength Int) (bit1_l)) = (uniq + 1)) ” &&
  “ (((@Zlength Int) (bitX_l)) = (uniq + 1)) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full bit0 (uniq + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (uniq + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (uniq + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (uniq + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (uniq + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (uniq + 1) ((2 * n) + 1))
  have hu := (PreH22.2.2.2.1 (by omega)).1
  have hc := dedup_compressed PreH4 (by omega) PreH8 PreH9 (by omega) PreH14 PreH13 PreH22
  sep_apply (int_shape_split bit0 (uniq+1) (2*n+1) (by omega))
  sep_apply (int_shape_split bit1 (uniq+1) (2*n+1) (by omega))
  sep_apply (int_shape_split bitX (uniq+1) (2*n+1) (by omega))
  sep_apply (shape_values32 bit0 (uniq+1))
  Intros b0
  pureIntros
  sep_apply (shape_values32 bit1 (uniq+1))
  Intros b1
  pureIntros
  sep_apply (shape_values32 bitX (uniq+1))
  Intros bX
  pureIntros
  Exists c_l cur_l b0 b1 bX
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_9 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_9
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l bit0_l bit1_l bitX_l nvals uniq PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (nvals + 1)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((((Znth k bit0_l_2 (0 : Int)) = (-1000000000)) ∧ ((Znth k bit1_l_2 (0 : Int)) = (-1000000000))) ∧ ((Znth k bitX_l_2 (0 : Int)) = (-1000000000)))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  have hb : ∀ q : Int, 0 ≤ q ∧ q < 0 → (Znth q bit0_l 0= -1000000000 ∧ Znth q bit1_l 0= -1000000000) ∧ Znth q bitX_l 0= -1000000000 := by intro q hq; omega
  Exists c_l vals_l bit0_l bit1_l bitX_l
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_10 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_10
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l bit0_l bit1_l bitX_l nvals uniq i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change (naive_C_Rules.IntArray.full bit0 (nvals + 1) ((@replace_Znth Int) (i) ((Znth i ((@replace_Znth Int) (i) ((Znth i ((@replace_Znth Int) (i) ((-1000000000)) (bitX_l)) (0 : Int))) (bit1_l)) (0 : Int))) (bit0_l)))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) ((@replace_Znth Int) (i) ((Znth i ((@replace_Znth Int) (i) ((-1000000000)) (bitX_l)) (0 : Int))) (bit1_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) ((@replace_Znth Int) (i) ((-1000000000)) (bitX_l)))
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (nvals + 1)) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((((Znth k bit0_l_2 (0 : Int)) = (-1000000000)) ∧ ((Znth k bit1_l_2 (0 : Int)) = (-1000000000))) ∧ ((Znth k bitX_l_2 (0 : Int)) = (-1000000000)))) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  rw [Znth_replace_Znth_Same 0 bitX_l i (-1000000000) (by omega),Znth_replace_Znth_Same 0 bit1_l i (-1000000000) (by omega)]
  have hl0 := Zlength_replace_Znth (l:=bit0_l) i (-1000000000)
  have hl1 := Zlength_replace_Znth (l:=bit1_l) i (-1000000000)
  have hlX := Zlength_replace_Znth (l:=bitX_l) i (-1000000000)
  have hb : ∀ q, 0 ≤ q ∧ q < i+1 → (Znth q (replace_Znth i (-1000000000) bit0_l) 0= -1000000000 ∧ Znth q (replace_Znth i (-1000000000) bit1_l) 0= -1000000000) ∧ Znth q (replace_Znth i (-1000000000) bitX_l) 0= -1000000000 := by
    intro q hq
    by_cases he : q=i
    · subst q
      rw [Znth_replace_Znth_Same 0 bit0_l i _ (by omega),Znth_replace_Znth_Same 0 bit1_l i _ (by omega),Znth_replace_Znth_Same 0 bitX_l i _ (by omega)]
      exact ⟨⟨rfl,rfl⟩,rfl⟩
    · rw [Znth_replace_Znth_Diff 0 bit0_l i q _ (by omega) (by omega) (by omega),Znth_replace_Znth_Diff 0 bit1_l i q _ (by omega) (by omega) (by omega),Znth_replace_Znth_Diff 0 bitX_l i q _ (by omega) (by omega) (by omega)]
      exact PreH20 q (by omega)
  Exists c_l vals_l (replace_Znth i (-1000000000) bit0_l) (replace_Znth i (-1000000000) bit1_l) (replace_Znth i (-1000000000) bitX_l)
  flat_entailer <;> first | assumption | exact True.intro | omega

theorem proof_of_solver_entail_wit_11 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_11
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l bit0_l bit1_l bitX_l nvals uniq i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  change (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.IntArray.full_shape dp0 n)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0 : (List Int), EX m1 : (List Int), EX mX : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0 (0 : Int))) ∧ ((Znth r m0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1 (0 : Int)))) ∧ ((Znth r m1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX (0 : Int)))) ∧ ((Znth r mX (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((1 <= (Znth k dp0_l (0 : Int))) ∧ ((Znth k dp0_l (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l m0 (0 : Int) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1 (0 : Int) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l mX ((0 : Int) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l (0 : Int) (0 : Int)) ” &&
  “ (ClampedBest1Upto values (0 : Int) (0 : Int)) ” &&
  “ (ClampedPrefixMax dp0_l ((0 : Int) - 1) (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  sep_apply (shape_values32 dp0 n)
  Intros dl
  pureIntros
  let m := SentinelTable nvals
  have hr0 : MaxBitRep m bit0_l nvals := sentinel_rep PreH7 (fun q hq => (PreH20 q (by omega)).1.1)
  have hr1 : MaxBitRep m bit1_l nvals := sentinel_rep PreH7 (fun q hq => (PreH20 q (by omega)).1.2)
  have hrX : MaxBitRep m bitX_l nvals := sentinel_rep PreH7 (fun q hq => (PreH20 q (by omega)).2)
  have hm0 : Bit0Model values vals_l dl m 0 nvals := sentinel_bit0 _ _ _ (by omega)
  have hm1 : Bit1Model values vals_l m 0 nvals := sentinel_bit1 _ _ (by omega)
  have hmX : Bit0Model values vals_l dl m (0-1) nvals := by
    refine ⟨sentinel_length (by omega),?_⟩
    intro q hq
    exact ⟨fun _ hj _ => by omega,Or.inl (sentinel_read (by omega))⟩
  have hc0 := clamped_prefix_zero dl
  have hc1 := clamped_best_zero values
  have hcX : ClampedPrefixMax dl (0-1) 0 := ⟨by omega,fun _ hj => by omega,Or.inl rfl⟩
  have hd := dp0_zero values dl
  have hdb : ∀ q : Int, 0 ≤ q ∧ q < 0 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n := by intro q hq; omega
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l (0 : Int))) ∧ ((Znth k bit0_l (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l (0 : Int)))) ∧ ((Znth k bit1_l (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l (0 : Int)))) ∧ ((Znth k bitX_l (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hh := PreH20 q (by omega)
    omega
  have hmodel : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m (0 : Int))) ∧ ((Znth r m (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m (0 : Int)))) ∧ ((Znth r m (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m (0 : Int)))) ∧ ((Znth r m (0 : Int)) <= n))) := by
    intro q hq
    have he : Znth q m 0= -1000000000 := sentinel_read hq
    omega
  Exists c_l vals_l dl bit0_l bit1_l bitX_l m m m
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual
