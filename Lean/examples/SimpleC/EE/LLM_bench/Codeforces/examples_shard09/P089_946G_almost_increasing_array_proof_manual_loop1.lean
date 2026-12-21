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
local instance cf09p089loop1Context : SacContext := ⟨naive_C_Rules⟩
local instance cf09p089loop1Arch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf09p089loop1Endian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_entail_wit_12_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_1
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) (retval_3 + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) (retval_5 + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= (retval_3 + 1)) ” &&
  “ ((retval_3 + 1) <= n) ” &&
  “ ((0 : Int) <= (retval_5 + 1)) ” &&
  “ ((retval_5 + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (retval_3+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(retval_3+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (retval_5+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(retval_5+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


theorem proof_of_solver_entail_wit_12_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_2
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) ((0 : Int) + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) (retval_5 + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= (retval_5 + 1)) ” &&
  “ ((retval_5 + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (0+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(0+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (retval_5+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(retval_5+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


theorem proof_of_solver_entail_wit_12_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_3
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) (retval_3 + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) (retval_5 + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= (retval_3 + 1)) ” &&
  “ ((retval_3 + 1) <= n) ” &&
  “ ((0 : Int) <= (retval_5 + 1)) ” &&
  “ ((retval_5 + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (retval_3+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(retval_3+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (retval_5+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(retval_5+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


theorem proof_of_solver_entail_wit_12_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_4
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) ((0 : Int) + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) (retval_5 + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= (retval_5 + 1)) ” &&
  “ ((retval_5 + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (0+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(0+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (retval_5+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(retval_5+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


theorem proof_of_solver_entail_wit_12_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_5
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) (retval_3 + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) (retval_4 + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= (retval_3 + 1)) ” &&
  “ ((retval_3 + 1) <= n) ” &&
  “ ((0 : Int) <= (retval_4 + 1)) ” &&
  “ ((retval_4 + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (retval_3+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(retval_3+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (retval_4+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(retval_4+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


theorem proof_of_solver_entail_wit_12_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_6
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) ((0 : Int) + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) (retval_4 + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= (retval_4 + 1)) ” &&
  “ ((retval_4 + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (0+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(0+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (retval_4+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(retval_4+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


theorem proof_of_solver_entail_wit_12_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_7
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) (retval_3 + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) ((0 : Int) + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= (retval_3 + 1)) ” &&
  “ ((retval_3 + 1) <= n) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) ((retval_3 + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (retval_3+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(retval_3+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (0+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(0+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


theorem proof_of_solver_entail_wit_12_8 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_8 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_goal.solver_entail_wit_12_8
  left
  intro values a n c dp0 vals bit0 bit1 bitX c_l vals_l dp0_l bit0_l bit1_l bitX_l m0 m1 mX nvals uniq i best0 best1 best0_prefix retval retval_2 retval_3 retval_4 retval_5 bit_l1 bit_l1_2 retval_6 bit_l1_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75
  change (naive_C_Rules.IntArray.full dp0 n ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bit_l1_3)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l)
  ** (naive_C_Rules.Int64Array.full c n c_l)
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit_l1_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit_l1)
  ** (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
|--
  EX c_l_2 : (List Int), EX vals_l_2 : (List Int), EX dp0_l_2 : (List Int), EX bit0_l_2 : (List Int), EX bit1_l_2 : (List Int), EX bitX_l_2 : (List Int), EX m0_2 : (List Int), EX m1_2 : (List Int), EX mX_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < n)) -> ((1 <= (Znth q values (0 : Int))) ∧ ((Znth q values (0 : Int)) <= 1000000000))) ” &&
  “ (nvals = uniq) ” &&
  “ (1 <= nvals) ” &&
  “ (nvals <= (2 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (c_l_2)) = n) ” &&
  “ (((@Zlength Int) (vals_l_2)) = (2 * n)) ” &&
  “ (((@Zlength Int) (dp0_l_2)) = n) ” &&
  “ (KeyPrefix values c_l_2 n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((1 - n) <= (Znth k c_l_2 (0 : Int))) ∧ ((Znth k c_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (2 * n))) -> (((-2000000000) <= (Znth k vals_l_2 (0 : Int))) ∧ ((Znth k vals_l_2 (0 : Int)) <= 2000000000))) ” &&
  “ (CompressedKeys values vals_l_2 nvals) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit0_l_2 (0 : Int))) ∧ ((Znth k bit0_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit1_l_2 (0 : Int)))) ∧ ((Znth k bit1_l_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bitX_l_2 (0 : Int)))) ∧ ((Znth k bitX_l_2 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (bit0_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bit1_l_2)) = (nvals + 1)) ” &&
  “ (((@Zlength Int) (bitX_l_2)) = (nvals + 1)) ” &&
  “ (MaxBitRep m0_2 bit0_l_2 nvals) ” &&
  “ (MaxBitRep m1_2 bit1_l_2 nvals) ” &&
  “ (MaxBitRep mX_2 bitX_l_2 nvals) ” &&
  “ forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r m0_2 (0 : Int))) ∧ ((Znth r m0_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r m1_2 (0 : Int)))) ∧ ((Znth r m1_2 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r mX_2 (0 : Int)))) ∧ ((Znth r mX_2 (0 : Int)) <= n))) ” &&
  “ (DP0Prefix values dp0_l_2 (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k dp0_l_2 (0 : Int))) ∧ ((Znth k dp0_l_2 (0 : Int)) <= n))) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 m0_2 (i + 1) nvals) ” &&
  “ (Bit1Model values vals_l_2 m1_2 (i + 1) nvals) ” &&
  “ (Bit0Model values vals_l_2 dp0_l_2 mX_2 ((i + 1) - 1) nvals) ” &&
  “ (ClampedPrefixMax dp0_l_2 (i + 1) ((0 : Int) + 1)) ” &&
  “ (ClampedBest1Upto values (i + 1) ((0 : Int) + 1)) ” &&
  “ (ClampedPrefixMax dp0_l_2 ((i + 1) - 1) (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int))) ” &&
  “ ((Znth (i - 1) ((@replace_Znth Int) (i) (((0 : Int) + 1)) (dp0_l)) (0 : Int)) <= n) ”
  &&  (naive_C_Rules.IntArray.full a n values)
  ** (naive_C_Rules.Int64Array.full c n c_l_2)
  ** (naive_C_Rules.IntArray.full vals (2 * n) vals_l_2)
  ** (naive_C_Rules.IntArray.full dp0 n dp0_l_2)
  ** (naive_C_Rules.IntArray.full bit0 (nvals + 1) bit0_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit0 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bit1 (nvals + 1) bit1_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bit1 (nvals + 1) ((2 * n) + 1))
  ** (naive_C_Rules.IntArray.full bitX (nvals + 1) bitX_l_2)
  ** (naive_C_Rules.IntArray.seg_shape bitX (nvals + 1) ((2 * n) + 1))
  let d0 : Int := (0+1)
  let dl := replace_Znth i d0 dp0_l
  let s0 := MaxBitInsert m0 retval d0
  have hk := PreH50 i (by omega)
  have hr0 : RankResult vals_l nvals (KeyAt values i) retval := by simpa only [hk] using PreH34
  have hr1 : RankResult vals_l nvals (KeyAt values i+1) retval_2 := by simpa only [hk] using PreH31
  have he0 : d0=max retval_3 0+1 := by dsimp only [d0]; omega
  have hbest0 := best0_step (show 0 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH64 hr0 PreH28
  rw [←he0] at hbest0
  have hbound0 := best0_bounds hbest0
  have hlen : Zlength dl=Zlength dp0_l := Zlength_replace_Znth _ _ _
  have hsame : Znth i dl 0=d0 := Znth_replace_Znth_Same 0 dp0_l i d0 (by omega)
  have hread : ∀ q, 0 ≤ q ∧ q < i → Znth q dl 0=Znth q dp0_l 0 := replace_prefix_read (by omega)
  have hdp : DP0Prefix values dl (i+1) := dp0_write (by omega) PreH62 hbest0
  have hdb : ∀ q, 0 ≤ q ∧ q < i+1 → 1 ≤ Znth q dl 0 ∧ Znth q dl 0 ≤ n :=
    prefix_bounds_write (by omega) PreH63 (by omega)
  have hm0 : Bit0Model values vals_l dl s0 (i+1) nvals :=
    bit0_insert PreH64 PreH53.1 (by omega) hread hsame hr0 (by unfold MaxBitNeg; omega)
  have hcl0 := clamped_step PreH67 (show 0 ≤ i by omega) hread hsame
  have hy0 : max best0 d0=(0+1) := by dsimp only [d0]; omega
  rw [hy0] at hcl0
  have hmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m0 0 ∧ Znth q m0 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q m1 0 ∧ Znth q m1 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q mX 0 ∧ Znth q mX 0 ≤ n := by
    intro q hq; have hh := PreH61 q hq; omega
  have hnewmb0 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s0 0 ∧ Znth q s0 0 ≤ n :=
    insert_bounds PreH64.1 (by have := hr0.1; omega) (by omega) hmb0
  let d1 : Int := (0+1)
  let s1 := MaxBitInsert m1 retval_2 d1
  let sx := MaxBitInsert mX retval_6 (Znth (i-1) dl 0)
  have he1 : d1=max (max retval_4 retval_5) 0+1 := by dsimp only [d1]; omega
  have hbest1 := best1_step (show 1 ≤ i ∧ i < Zlength values by omega) PreH53 PreH62 PreH65 PreH66 hr1 PreH23 PreH19
  rw [←he1] at hbest1
  have hbound1 := best1_bounds hbest1
  have hm1 : Bit1Model values vals_l s1 (i+1) nvals :=
    bit1_insert PreH65 PreH53.1 (by omega) hr1 hbest1 (by unfold MaxBitNeg; omega)
  have hcl1 := clamped_best1_step PreH68 (show 0 ≤ i by omega) hbest1
  have hy1 : max best1 d1=(0+1) := by dsimp only [d1]; omega
  rw [hy1] at hcl1
  have hkx := PreH50 (i-1) (by omega)
  have hrx : RankResult vals_l nvals (KeyAt values (i-1)) retval_6 := by simpa only [hkx] using PreH5
  have hpread := hread (i-1) (by omega)
  have hpread_expanded := hpread
  dsimp only [dl,d0] at hpread_expanded
  have hpbound := PreH63 (i-1) (by omega)
  have hmxraw := bit0_insert PreH66 PreH53.1 (show 0 ≤ i-1 by omega)
    (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl) hrx
    (show MaxBitNeg < Znth (i-1) dl 0 by unfold MaxBitNeg; omega)
  have hmx : Bit0Model values vals_l dl sx ((i+1)-1) nvals := by
    simpa only [show i-1+1=(i+1)-1 by omega] using hmxraw
  have hclxraw := clamped_step PreH69 (show 0 ≤ i-1 by omega) (fun q hq => hread q (by omega)) (show Znth (i-1) dl 0=Znth (i-1) dl 0 from rfl)
  have hyx : max best0_prefix (Znth (i-1) dl 0)=Znth (i-1) dl 0 := by dsimp only [dl,d0]; omega
  have hclx : ClampedPrefixMax dl ((i+1)-1) (Znth (i-1) dl 0) := by
    simpa only [show i-1+1=(i+1)-1 by omega,hyx] using hclxraw
  have hnewmb1 : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q s1 0 ∧ Znth q s1 0 ≤ n :=
    insert_bounds PreH65.1 (by have := hr1.1; omega) (by omega) hmb1
  have hnewmbX : ∀ q, 0 ≤ q ∧ q ≤ nvals → -1000000000 ≤ Znth q sx 0 ∧ Znth q sx 0 ≤ n :=
    insert_bounds PreH66.1 (by have := hrx.1; omega) (by omega) hmbX
  have hbits : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (nvals + 1))) -> (((((((-1000000000) <= (Znth k bit_l1 (0 : Int))) ∧ ((Znth k bit_l1 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_2 (0 : Int)))) ∧ ((Znth k bit_l1_2 (0 : Int)) <= 1000000000)) ∧ ((-1000000000) <= (Znth k bit_l1_3 (0 : Int)))) ∧ ((Znth k bit_l1_3 (0 : Int)) <= 1000000000))) := by
    intro q hq
    have hb_bit_l1 := PreH14 q hq
    have hb_bit_l1_2 := PreH10 q hq
    have hb_bit_l1_3 := PreH3 q hq
    omega
  have hmodels : forall (r : Int), ((((0 : Int) <= r) ∧ (r <= nvals)) -> (((((((-1000000000) <= (Znth r s0 (0 : Int))) ∧ ((Znth r s0 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r s1 (0 : Int)))) ∧ ((Znth r s1 (0 : Int)) <= n)) ∧ ((-1000000000) <= (Znth r sx (0 : Int)))) ∧ ((Znth r sx (0 : Int)) <= n))) := by
    intro q hq
    have hh0 := hnewmb0 q hq
    have hh1 := hnewmb1 q hq
    have hhX := hnewmbX q hq
    omega
  Exists c_l vals_l dl bit_l1 bit_l1_2 bit_l1_3 s0 s1 sx
  flat_entailer <;> first | assumption | exact True.intro | omega


end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_proof_manual
