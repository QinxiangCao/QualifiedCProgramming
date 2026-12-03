import SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal
import SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_proof_auto

namespace SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_proof_manual
open SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_lib
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev rules : AggregateRules := { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

private theorem merge_row (p i n rp : Int) (table : List (List Int)) (row : List Int)
    (hi : 0≤i ∧ i<n) (hlen : Zlength row=n) :
    (rules.IntArray.full rp n row ** SGRest p n i rp table ** ((p+i*sizeof(PTR)) # Ptr |-> rp)) |--
    rules.IntPtrArray2.full p n (replace_Znth i row table) := by
  have hm := rules.IntPtrArray2.missing_i_merge_to_full p i n rp table row hi
  change (((p+i*sizeof(PTR)) # Ptr |-> rp) ** rules.IntArray.full rp (Zlength row) row ** SGRest p n i rp table) |-- _ at hm
  rw [hlen] at hm
  sep_apply hm
  exact fun _ h => h

theorem proof_of_stone_game_safety_wit_6 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_safety_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_safety_wit_6
  left
  intro xs piles n dp table row_ptr i j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  have hp := PreH4 i (by omega)
  have hc := PreH6 (i+1) (j) (by omega) (by omega)
  rw [Znth_indep table (i+1) [] __default (by omega)] at hc
  entailer!

theorem proof_of_stone_game_safety_wit_9 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_safety_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_safety_wit_9
  left
  intro xs piles n dp table row_ptr i j take_left __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  have hp := PreH4 j (by omega)
  have hc := PreH6 (i) (j-1) (by omega) (by omega)
  rw [Znth_indep table (i) [] __default (by omega)] at hc
  entailer!

theorem proof_of_stone_game_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_1
  left
  intro xs rows piles n dp __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  prop_apply (rules.IntArray.full_Zlength piles n xs)
  pureIntros
  have hp : SGPiles xs := by intro i hi; exact PreH5 i (by omega)
  have hs : SGShape rows n := by
    refine ⟨PreH6, ?_⟩
    intro r hr
    rw [Znth_indep rows r [] __default (by omega)]
    exact PreH7 r hr
  have hb : SGBounded rows n := by
    intro r c hr hc
    rw [Znth_indep rows r [] __default (by omega), PreH8 r c (by omega)]
    omega
  have ho := SGOuter_init xs rows n
  have hl := PreH7 (n-1) (by omega)
  Exists rows
  entailer!

theorem proof_of_stone_game_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_2
  right
  intro xs n dp table i row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  have hl := PreH9 (i) (by omega)
  Exists table
  unfold SGRest
  rw [hl]
  entailer!

theorem proof_of_stone_game_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_4
  right
  intro xs n dp table i j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hl := PreH9 (i+1) (by omega)
  Exists table
  unfold SGRest
  rw [hl]
  entailer!

theorem proof_of_stone_game_entail_wit_8 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_8
  right
  intro xs n dp table i row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  have he : i = -1 := by omega
  subst i
  have hl := PreH9 (0) (by omega)
  Exists table
  unfold SGRest
  rw [hl]
  entailer!

theorem proof_of_stone_game_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_7
  right
  intro xs n table i j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have ho := SG_row_done xs table n i j PreH16 (by omega) (by omega)
  entailer!

theorem proof_of_stone_game_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_3
  right
  intro xs n dp table row_ptr i __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  rw [Znth_indep table i __default [] (by omega)] at *
  have hp := PreH4 i (by omega)
  have hs := SGUpdate_shape table n i i (Znth i xs 0) PreH5 (by omega) (by omega)
  have hb := SGUpdate_bounded table n i i (Znth i xs 0) PreH5 PreH6 (by omega) (by omega) (by omega)
  have hd := SG_diagonal xs table n i PreH5 PreH11 (by omega)
  have hh := SGShape_default _ _ __default hs
  have hrow := hh.2 i (by omega)
  have hnext : i+1<n → Zlength (Znth (i+1) (SGUpdate table i i (Znth i xs 0)) __default)=n :=
    fun h => hh.2 (i+1) (by omega)
  sep_apply (merge_row dp i n row_ptr table (replace_Znth i (Znth i xs 0) (Znth i table [])) (by omega) (by simpa only [Zlength_replace_Znth] using PreH12))
  Exists (SGUpdate table i i (Znth i xs 0))
  entailer!

theorem proof_of_stone_game_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_5
  right
  intro xs n dp table row_ptr i j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  sep_apply (merge_row dp (i+1) n row_ptr table (Znth (i+1) table __default) (by omega) PreH14)
  rw [replace_Znth_Znth]
  sep_apply (rules.IntPtrArray2.full_split_to_missing_i dp i n table (by omega))
  Intros rp
  have hd := Znth_indep table i [] __default (by omega)
  have hl := PreH8 i (by omega)
  Exists table rp
  unfold SGRest
  simp only [hd, hl]
  entailer!

theorem proof_of_stone_game_entail_wit_6_1 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_6_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_6_1
  right
  intro xs n dp table row_ptr i j take_left __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  rw [Znth_indep table i __default [] (by omega)] at *
  rw [Znth_indep table (i+1) __default [] (by omega)] at PreH15
  have hl := SG_left_cell xs table n i j PreH14 (by omega) (by omega)
  have hr := SG_right_cell xs table n i j PreH14 (by omega)
  have hv : take_left = stone_score xs i j := by
    rw [stone_recurrence xs i j (by omega), ← hl, ← hr]
    omega
  rw [hv]
  have hbnd := stone_score_bound xs n i j PreH5 PreH4 (by omega) (by omega) PreH3
  have hs := SGUpdate_shape table n i j (stone_score xs i j) PreH6 (by omega) (by omega)
  have hb := SGUpdate_bounded table n i j (stone_score xs i j) PreH6 PreH7 (by omega) (by omega) hbnd
  have hd := SG_inner_step xs table n i j PreH6 PreH14 (by omega) (by omega)
  have hh := SGShape_default _ _ __default hs
  have hrow := hh.2 i (by omega)
  have hnext : i+1<n → Zlength (Znth (i+1) (SGUpdate table i j (stone_score xs i j)) __default)=n :=
    fun h => hh.2 (i+1) (by omega)
  sep_apply (merge_row dp i n row_ptr table (replace_Znth j (stone_score xs i j) (Znth i table [])) (by omega) (by simpa only [Zlength_replace_Znth] using PreH16))
  Exists (SGUpdate table i j (stone_score xs i j))
  entailer!

theorem proof_of_stone_game_entail_wit_6_2 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_6_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_entail_wit_6_2
  right
  intro xs n dp table row_ptr i j take_left __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  rw [Znth_indep table i __default [] (by omega)] at *
  rw [Znth_indep table (i+1) __default [] (by omega)] at PreH15
  have hl := SG_left_cell xs table n i j PreH14 (by omega) (by omega)
  have hr := SG_right_cell xs table n i j PreH14 (by omega)
  have hv : (Znth j xs 0 - Znth (j-1) (Znth i table []) 0) = stone_score xs i j := by
    rw [stone_recurrence xs i j (by omega), ← hl, ← hr]
    omega
  rw [hv]
  have hbnd := stone_score_bound xs n i j PreH5 PreH4 (by omega) (by omega) PreH3
  have hs := SGUpdate_shape table n i j (stone_score xs i j) PreH6 (by omega) (by omega)
  have hb := SGUpdate_bounded table n i j (stone_score xs i j) PreH6 PreH7 (by omega) (by omega) hbnd
  have hd := SG_inner_step xs table n i j PreH6 PreH14 (by omega) (by omega)
  have hh := SGShape_default _ _ __default hs
  have hrow := hh.2 i (by omega)
  have hnext : i+1<n → Zlength (Znth (i+1) (SGUpdate table i j (stone_score xs i j)) __default)=n :=
    fun h => hh.2 (i+1) (by omega)
  sep_apply (merge_row dp i n row_ptr table (replace_Znth j (stone_score xs i j) (Znth i table [])) (by omega) (by simpa only [Zlength_replace_Znth] using PreH16))
  Exists (SGUpdate table i j (stone_score xs i j))
  entailer!

theorem proof_of_stone_game_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_return_wit_1
  left
  intro xs piles n dp table row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  have hfull : ∀ r c, (0≤r ∧ r≤c) ∧ c<n → Znth c (Znth r table __default) 0 = stone_score xs r c := by
    intro r c h
    rw [Znth_indep table r __default [] (by omega)]
    exact PreH10 r c h.1 h.2 (by omega)
  have hc := hfull 0 (n-1) (by omega)
  have hresult : StoneResult xs 0 := by
    unfold StoneResult
    rw [PreH4]
    rw [if_neg (by omega)]
  sep_apply (merge_row dp 0 n row_ptr table (Znth 0 table __default) (by omega) PreH11)
  rw [replace_Znth_Znth]
  Exists table
  entailer!

theorem proof_of_stone_game_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_goal.stone_game_return_wit_2
  left
  intro xs piles n dp table row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  have hfull : ∀ r c, (0≤r ∧ r≤c) ∧ c<n → Znth c (Znth r table __default) 0 = stone_score xs r c := by
    intro r c h
    rw [Znth_indep table r __default [] (by omega)]
    exact PreH10 r c h.1 h.2 (by omega)
  have hc := hfull 0 (n-1) (by omega)
  have hresult : StoneResult xs 1 := by
    unfold StoneResult
    rw [PreH4]
    rw [if_pos (by omega)]
  sep_apply (merge_row dp 0 n row_ptr table (Znth 0 table __default) (by omega) PreH11)
  rw [replace_Znth_Znth]
  Exists table
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.stone_game.stone_game_proof_manual
