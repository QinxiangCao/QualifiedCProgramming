import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2

open SimpleC.EE.LLM_bench.Codeforces.Array2

private theorem gesture_nonempty (g : List Int) (hg : Gesture g) : 0<Zlength g := by
  rcases hg with rfl|rfl|rfl <;> decide

private noncomputable def canonical_beats_return_wit_1 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) = 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 115)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH4 : ((0 : Int) <= ia)) (PreH5 : (ia < 3)) (PreH6 : ((0 : Int) <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia ≠ ib)) (PreH9 : (((@Zlength (List Int)) (players)) = 3)) (PreH10 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH11 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ” &&
  “ ((1 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) = 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 115)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH4 : ((0 : Int) <= ia)) (PreH5 : (ia < 3)) (PreH6 : ((0 : Int) <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia ≠ ib)) (PreH9 : (((@Zlength (List Int)) (players)) = 3)) (PreH10 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH11 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((1 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
)

theorem proof_of_beats_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_return_wit_1 := by
  change canonical_beats_return_wit_1
  unfold canonical_beats_return_wit_1
  right
  pre_process
  have hca := PreH12 ia (by omega)
  have hcb := PreH12 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hb := mixed_read_restore game_mem ib (Znth 0 (Znth ib players []) 0) __default (by omega) (hcb.1.2 0 (by omega))
  try rw [ha.2] at PreH1
  try rw [ha.2] at PreH2
  try rw [ha.2] at PreH3
  try rw [ha.2] at PreH4
  rw [ha.2,hb.2]
  have ga := gesture_at players ia (by omega) PreH10
  have gb := gesture_at players ib (by omega) PreH10
  try rw [ha.1] at PreH1
  try rw [hb.1] at PreH1
  try rw [ha.1] at PreH2
  try rw [hb.1] at PreH2
  try rw [ha.1] at PreH3
  try rw [hb.1] at PreH3
  try rw [ha.1] at PreH4
  try rw [hb.1] at PreH4
  try rw [ha.1] at PreH5
  try rw [hb.1] at PreH5
  try rw [ha.1] at PreH6
  try rw [hb.1] at PreH6
  have hs : Beats (Znth ia players []) (Znth ib players []) := Or.inr (Or.inl ⟨gesture_of_head_scissors _ ga (by assumption),gesture_of_head_paper _ gb (by assumption)⟩)
  entailer!

private noncomputable def canonical_beats_return_wit_2 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) = 115)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 114)) (PreH3 : ((0 : Int) <= ia)) (PreH4 : (ia < 3)) (PreH5 : ((0 : Int) <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia ≠ ib)) (PreH8 : (((@Zlength (List Int)) (players)) = 3)) (PreH9 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH10 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ” &&
  “ ((1 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) = 115)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 114)) (PreH3 : ((0 : Int) <= ia)) (PreH4 : (ia < 3)) (PreH5 : ((0 : Int) <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia ≠ ib)) (PreH8 : (((@Zlength (List Int)) (players)) = 3)) (PreH9 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH10 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((1 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
)

theorem proof_of_beats_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_return_wit_2 := by
  change canonical_beats_return_wit_2
  unfold canonical_beats_return_wit_2
  right
  pre_process
  have hca := PreH11 ia (by omega)
  have hcb := PreH11 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hb := mixed_read_restore game_mem ib (Znth 0 (Znth ib players []) 0) __default (by omega) (hcb.1.2 0 (by omega))
  try rw [ha.2] at PreH1
  try rw [ha.2] at PreH2
  try rw [ha.2] at PreH3
  try rw [ha.2] at PreH4
  rw [ha.2,hb.2]
  have ga := gesture_at players ia (by omega) PreH9
  have gb := gesture_at players ib (by omega) PreH9
  try rw [ha.1] at PreH1
  try rw [hb.1] at PreH1
  try rw [ha.1] at PreH2
  try rw [hb.1] at PreH2
  try rw [ha.1] at PreH3
  try rw [hb.1] at PreH3
  try rw [ha.1] at PreH4
  try rw [hb.1] at PreH4
  try rw [ha.1] at PreH5
  try rw [hb.1] at PreH5
  have hs : Beats (Znth ia players []) (Znth ib players []) := Or.inl ⟨gesture_of_head_rock _ ga (by assumption),gesture_of_head_scissors _ gb (by assumption)⟩
  entailer!

private noncomputable def canonical_beats_return_wit_3 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) ≠ 114)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 112)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ” &&
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) ≠ 114)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 112)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
)

theorem proof_of_beats_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_return_wit_3 := by
  change canonical_beats_return_wit_3
  unfold canonical_beats_return_wit_3
  right
  pre_process
  have hca := PreH13 ia (by omega)
  have hcb := PreH13 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hb := mixed_read_restore game_mem ib (Znth 0 (Znth ib players []) 0) __default (by omega) (hcb.1.2 0 (by omega))
  try rw [ha.2] at PreH1
  try rw [ha.2] at PreH2
  try rw [ha.2] at PreH3
  try rw [ha.2] at PreH4
  rw [ha.2,hb.2]
  have ga := gesture_at players ia (by omega) PreH11
  have gb := gesture_at players ib (by omega) PreH11
  try rw [ha.1] at PreH1
  try rw [hb.1] at PreH1
  try rw [ha.1] at PreH2
  try rw [hb.1] at PreH2
  try rw [ha.1] at PreH3
  try rw [hb.1] at PreH3
  try rw [ha.1] at PreH4
  try rw [hb.1] at PreH4
  try rw [ha.1] at PreH5
  try rw [hb.1] at PreH5
  try rw [ha.1] at PreH6
  try rw [hb.1] at PreH6
  try rw [ha.1] at PreH7
  try rw [hb.1] at PreH7
  have hs : ¬Beats (Znth ia players []) (Znth ib players []) := by
    intro hwin
    have hh := beats_heads _ _ hwin
    omega
  entailer!

private noncomputable def canonical_beats_return_wit_4 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) = 114)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 112)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ” &&
  “ ((1 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) = 114)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 112)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((1 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
)

theorem proof_of_beats_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_return_wit_4 := by
  change canonical_beats_return_wit_4
  unfold canonical_beats_return_wit_4
  right
  pre_process
  have hca := PreH13 ia (by omega)
  have hcb := PreH13 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hb := mixed_read_restore game_mem ib (Znth 0 (Znth ib players []) 0) __default (by omega) (hcb.1.2 0 (by omega))
  try rw [ha.2] at PreH1
  try rw [ha.2] at PreH2
  try rw [ha.2] at PreH3
  try rw [ha.2] at PreH4
  rw [ha.2,hb.2]
  have ga := gesture_at players ia (by omega) PreH11
  have gb := gesture_at players ib (by omega) PreH11
  try rw [ha.1] at PreH1
  try rw [hb.1] at PreH1
  try rw [ha.1] at PreH2
  try rw [hb.1] at PreH2
  try rw [ha.1] at PreH3
  try rw [hb.1] at PreH3
  try rw [ha.1] at PreH4
  try rw [hb.1] at PreH4
  try rw [ha.1] at PreH5
  try rw [hb.1] at PreH5
  try rw [ha.1] at PreH6
  try rw [hb.1] at PreH6
  try rw [ha.1] at PreH7
  try rw [hb.1] at PreH7
  have hs : Beats (Znth ia players []) (Znth ib players []) := Or.inr (Or.inr ⟨gesture_of_head_paper _ ga (by assumption),gesture_of_head_rock _ gb (by assumption)⟩)
  entailer!

private noncomputable def canonical_beats_return_wit_5 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH4 : ((0 : Int) <= ia)) (PreH5 : (ia < 3)) (PreH6 : ((0 : Int) <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia ≠ ib)) (PreH9 : (((@Zlength (List Int)) (players)) = 3)) (PreH10 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH11 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ” &&
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH4 : ((0 : Int) <= ia)) (PreH5 : (ia < 3)) (PreH6 : ((0 : Int) <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia ≠ ib)) (PreH9 : (((@Zlength (List Int)) (players)) = 3)) (PreH10 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH11 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
)

theorem proof_of_beats_return_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_return_wit_5 := by
  change canonical_beats_return_wit_5
  unfold canonical_beats_return_wit_5
  right
  pre_process
  have hca := PreH12 ia (by omega)
  have hcb := PreH12 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hb := mixed_read_restore game_mem ib (Znth 0 (Znth ib players []) 0) __default (by omega) (hcb.1.2 0 (by omega))
  try rw [ha.2] at PreH1
  try rw [ha.2] at PreH2
  try rw [ha.2] at PreH3
  try rw [ha.2] at PreH4
  rw [ha.2,hb.2]
  have ga := gesture_at players ia (by omega) PreH10
  have gb := gesture_at players ib (by omega) PreH10
  try rw [ha.1] at PreH1
  try rw [hb.1] at PreH1
  try rw [ha.1] at PreH2
  try rw [hb.1] at PreH2
  try rw [ha.1] at PreH3
  try rw [hb.1] at PreH3
  try rw [ha.1] at PreH4
  try rw [hb.1] at PreH4
  try rw [ha.1] at PreH5
  try rw [hb.1] at PreH5
  try rw [ha.1] at PreH6
  try rw [hb.1] at PreH6
  have hs : ¬Beats (Znth ia players []) (Znth ib players []) := by
    intro hwin
    have hh := beats_heads _ _ hwin
    omega
  entailer!

private noncomputable def canonical_beats_return_wit_6 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) ≠ 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ” &&
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 115)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) ≠ 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
)

theorem proof_of_beats_return_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_return_wit_6 := by
  change canonical_beats_return_wit_6
  unfold canonical_beats_return_wit_6
  right
  pre_process
  have hca := PreH13 ia (by omega)
  have hcb := PreH13 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hb := mixed_read_restore game_mem ib (Znth 0 (Znth ib players []) 0) __default (by omega) (hcb.1.2 0 (by omega))
  try rw [ha.2] at PreH1
  try rw [ha.2] at PreH2
  try rw [ha.2] at PreH3
  try rw [ha.2] at PreH4
  rw [ha.2,hb.2]
  have ga := gesture_at players ia (by omega) PreH11
  have gb := gesture_at players ib (by omega) PreH11
  try rw [ha.1] at PreH1
  try rw [hb.1] at PreH1
  try rw [ha.1] at PreH2
  try rw [hb.1] at PreH2
  try rw [ha.1] at PreH3
  try rw [hb.1] at PreH3
  try rw [ha.1] at PreH4
  try rw [hb.1] at PreH4
  try rw [ha.1] at PreH5
  try rw [hb.1] at PreH5
  try rw [ha.1] at PreH6
  try rw [hb.1] at PreH6
  try rw [ha.1] at PreH7
  try rw [hb.1] at PreH7
  have hs : ¬Beats (Znth ia players []) (Znth ib players []) := by
    intro hwin
    have hh := beats_heads _ _ hwin
    omega
  entailer!

private noncomputable def canonical_beats_return_wit_7 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) ≠ 112)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int))))) ” &&
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 112)) (PreH2 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int))) ≠ 112)) (PreH3 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) = 115)) (PreH4 : (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int))) ≠ 114)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ib) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)) ((0 : Int)))))) ((Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default)))) (( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))))
|--
  “ (((0 : Int) = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (ia) (players) ((@List.nil Int))) ((@Znth (List Int)) (ib) (players) ((@List.nil Int)))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
)

theorem proof_of_beats_return_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_return_wit_7 := by
  change canonical_beats_return_wit_7
  unfold canonical_beats_return_wit_7
  right
  pre_process
  have hca := PreH13 ia (by omega)
  have hcb := PreH13 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hb := mixed_read_restore game_mem ib (Znth 0 (Znth ib players []) 0) __default (by omega) (hcb.1.2 0 (by omega))
  try rw [ha.2] at PreH1
  try rw [ha.2] at PreH2
  try rw [ha.2] at PreH3
  try rw [ha.2] at PreH4
  rw [ha.2,hb.2]
  have ga := gesture_at players ia (by omega) PreH11
  have gb := gesture_at players ib (by omega) PreH11
  try rw [ha.1] at PreH1
  try rw [hb.1] at PreH1
  try rw [ha.1] at PreH2
  try rw [hb.1] at PreH2
  try rw [ha.1] at PreH3
  try rw [hb.1] at PreH3
  try rw [ha.1] at PreH4
  try rw [hb.1] at PreH4
  try rw [ha.1] at PreH5
  try rw [hb.1] at PreH5
  try rw [ha.1] at PreH6
  try rw [hb.1] at PreH6
  try rw [ha.1] at PreH7
  try rw [hb.1] at PreH7
  have hs : ¬Beats (Znth ia players []) (Znth ib players []) := by
    intro hwin
    have hh := beats_heads _ _ hwin
    omega
  entailer!

private noncomputable def canonical_beats_partial_solve_wit_1_pure : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((0 : Int) <= ia)) (PreH2 : (ia < 3)) (PreH3 : ((0 : Int) <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia ≠ ib)) (PreH6 : (((@Zlength (List Int)) (players)) = 3)) (PreH7 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH8 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  ((( &( "ac" ) )) # Char |->_)
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "ia" ) )) # Int |-> (ia))
  ** ((( &( "ib" ) )) # Int |-> (ib))
  ** (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ia game_mem __default) (0 : Int)) ”
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (ib <= INT_MAX)) (PreH2 : (ia <= INT_MAX)) (PreH3 : (ib >= INT_MIN)) (PreH4 : (ia >= INT_MIN)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  ((( &( "ac" ) )) # Char |->_)
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "ia" ) )) # Int |-> (ia))
  ** ((( &( "ib" ) )) # Int |-> (ib))
  ** (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ia game_mem __default) (0 : Int)) ”
)

theorem proof_of_beats_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_partial_solve_wit_1_pure := by
  change canonical_beats_partial_solve_wit_1_pure
  unfold canonical_beats_partial_solve_wit_1_pure
  right
  pre_process
  have hca := PreH13 ia (by omega)
  have hcb := PreH13 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  have hc := hca.1.2 0 (by omega)
  have hs : mixed_def (Znth ia game_mem __default) 0 := by
    unfold mixed_def
    rw [Znth_indep game_mem ia __default [] (by omega)]
    exact ⟨_,hc⟩
  entailer!

private noncomputable def canonical_beats_partial_solve_wit_2_pure : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : ((0 : Int) <= ia)) (PreH2 : (ia < 3)) (PreH3 : ((0 : Int) <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia ≠ ib)) (PreH6 : (((@Zlength (List Int)) (players)) = 3)) (PreH7 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH8 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  ((( &( "bc" ) )) # Char |->_)
  ** (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))
  ** ((( &( "ac" ) )) # Char |-> (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "ia" ) )) # Int |-> (ia))
  ** ((( &( "ib" ) )) # Int |-> (ib))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default) (0 : Int)) ”
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (ia : Int) (ib : Int) ,
forall (__default : (List (Option Int))),
forall (PreH1 : (ib <= INT_MAX)) (PreH2 : (ia <= INT_MAX)) (PreH3 : (ib >= INT_MIN)) (PreH4 : (ia >= INT_MIN)) (PreH5 : ((0 : Int) <= ia)) (PreH6 : (ia < 3)) (PreH7 : ((0 : Int) <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia ≠ ib)) (PreH10 : (((@Zlength (List Int)) (players)) = 3)) (PreH11 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH12 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH13 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  ((( &( "bc" ) )) # Char |->_)
  ** (naive_C_Rules.CharArray2.mixed_full g 3 16 ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)))
  ** ((( &( "ac" ) )) # Char |-> (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "ia" ) )) # Int |-> (ia))
  ** ((( &( "ib" ) )) # Int |-> (ib))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_def  (Znth ib ( SimpleC.EE.LLM_bench.Codeforces.Array2.replace_mixed_row  (ia) (((@replace_Znth (Option Int)) ((0 : Int)) (((@Option.some Int) (( SimpleC.EE.LLM_bench.Codeforces.Array2.mixed_val  ((Znth ia game_mem __default)) ((0 : Int)))))) ((Znth ia game_mem __default)))) (game_mem)) __default) (0 : Int)) ”
)

theorem proof_of_beats_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.beats_partial_solve_wit_2_pure := by
  change canonical_beats_partial_solve_wit_2_pure
  unfold canonical_beats_partial_solve_wit_2_pure
  right
  pre_process
  have hca := PreH13 ia (by omega)
  have hcb := PreH13 ib (by omega)
  have hla := hca.1.1.1.1
  have hlb := hcb.1.1.1.1
  have ha := mixed_read_restore game_mem ia (Znth 0 (Znth ia players []) 0) __default (by omega) (hca.1.2 0 (by omega))
  rw [ha.2]
  have hc := hcb.1.2 0 (by omega)
  have hs : mixed_def (Znth ib game_mem __default) 0 := by
    unfold mixed_def
    rw [Znth_indep game_mem ib __default [] (by omega)]
    exact ⟨_,hc⟩
  entailer!

private noncomputable def canonical_solver_entail_wit_1 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) ,
forall (PreH1 : (((@Zlength (List Int)) (players)) = 3)) (PreH2 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH3 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (i) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (i) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (i) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 3) ” &&
  “ (((@Zlength (List Int)) (players)) = 3) ” &&
  “ (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int)))) ” &&
  “ (((@Zlength (List (Option Int))) (game_mem)) = 3) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int))))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) ,
forall (PreH1 : (((@Zlength (List Int)) (players)) = 3)) (PreH2 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH3 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (i) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < ((@Zlength Int) (((@Znth (List Int)) (i) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Znth (List Int)) (i) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (i) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (i) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int))))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_entail_wit_1 := by
  change canonical_solver_entail_wit_1
  unfold canonical_solver_entail_wit_1
  right
  intro players game_mem PreH1 PreH2 PreH3 PreH4 state hh
  exact ⟨by intro k hk;omega,hh.2⟩

private noncomputable def canonical_solver_entail_wit_2_1 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH5 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (List Int)) (players)) = 3)) (PreH10 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH11 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 3) ” &&
  “ (((@Zlength (List Int)) (players)) = 3) ” &&
  “ (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int)))) ” &&
  “ (((@Zlength (List (Option Int))) (game_mem)) = 3) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int))))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH5 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (List Int)) (players)) = 3)) (PreH10 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH11 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int))))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_entail_wit_2_1 := by
  intro players game_mem g i retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 state hh
  refine ⟨(by change 0 ≤ i + 1; omega), (by change i + 1 ≤ 3; omega), PreH9, PreH10, PreH11, PreH12, ?_, hh⟩
  intro k hk hwin
  by_cases hki : k=i
  · subst k
    exact PreH5 PreH1 hwin.1
  · exact PreH13 k (by omega) hwin

private noncomputable def canonical_solver_entail_wit_2_2 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH5 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH10 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH11 : (i < 3)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 3)) (PreH14 : (((@Zlength (List Int)) (players)) = 3)) (PreH15 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH16 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH17 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 3) ” &&
  “ (((@Zlength (List Int)) (players)) = 3) ” &&
  “ (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int)))) ” &&
  “ (((@Zlength (List (Option Int))) (game_mem)) = 3) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int))))))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (0 : Int))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH5 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH6 : (retval ≠ (0 : Int))) (PreH7 : ((0 : Int) <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH10 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH11 : (i < 3)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= 3)) (PreH14 : (((@Zlength (List Int)) (players)) = 3)) (PreH15 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH16 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH17 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  TT && emp 
|--
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int))))))) ”
  &&  emp
)

theorem proof_of_solver_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_entail_wit_2_2 := by
  intro players game_mem g i retval retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 state hh
  refine ⟨(by change 0 ≤ i + 1; omega), (by change i + 1 ≤ 3; omega), PreH14, PreH15, PreH16, PreH17, ?_, hh⟩
  intro k hk hwin
  by_cases hki : k=i
  · subst k
    exact PreH5 PreH1 hwin.2
  · exact PreH18 k (by omega) hwin

private noncomputable def canonical_solver_return_wit_1 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) ,
forall (PreH1 : (i >= 3)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (List Int)) (players)) = 3)) (PreH5 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH6 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (63 = (Znth (0 : Int) result (0 : Int))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (i : Int) ,
forall (PreH1 : (i >= 3)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (List Int)) (players)) = 3)) (PreH5 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH6 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  TT && emp 
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (63 = (Znth (0 : Int) result (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_return_wit_1 := by
  change canonical_solver_return_wit_1
  unfold canonical_solver_return_wit_1
  right
  pre_process
  have h0 := PreH8 0 (by omega)
  have h1 := PreH8 1 (by omega)
  have h2 := PreH8 2 (by omega)
  change ¬(Beats (Znth 0 players []) (Znth 1 players []) ∧ Beats (Znth 0 players []) (Znth 2 players [])) at h0
  change ¬(Beats (Znth 1 players []) (Znth 2 players []) ∧ Beats (Znth 1 players []) (Znth 0 players [])) at h1
  change ¬(Beats (Znth 2 players []) (Znth 0 players []) ∧ Beats (Znth 2 players []) (Znth 1 players [])) at h2
  have hs : Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [63] := Or.inr (Or.inr (Or.inr ⟨rfl,h0,fun h => h1 ⟨h.2,h.1⟩,h2⟩))
  Exists ([63] : List Int)
  entailer!

private noncomputable def canonical_solver_return_wit_2 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= 1)) (PreH5 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH6 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH11 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH12 : (i < 3)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= 3)) (PreH15 : (((@Zlength (List Int)) (players)) = 3)) (PreH16 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH17 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (70 = (Znth (0 : Int) result (0 : Int))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : ((0 : Int) <= retval_2)) (PreH4 : (retval_2 <= 1)) (PreH5 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH6 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH7 : (retval ≠ (0 : Int))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH11 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH12 : (i < 3)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= 3)) (PreH15 : (((@Zlength (List Int)) (players)) = 3)) (PreH16 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH17 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH18 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH19 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  TT && emp 
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (70 = (Znth (0 : Int) result (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_return_wit_2 := by
  change canonical_solver_return_wit_2
  unfold canonical_solver_return_wit_2
  right
  pre_process
  have hi : i=0 := PreH1
  subst i
  have h1 := PreH10 PreH7
  have h2 := PreH5 PreH2
  have hs : Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [70] := Or.inl ⟨rfl,h1,h2⟩
  Exists ([70] : List Int)
  entailer!

private noncomputable def canonical_solver_return_wit_3 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i = 1)) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH7 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH12 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (List Int)) (players)) = 3)) (PreH17 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH18 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (77 = (Znth (0 : Int) result (0 : Int))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i = 1)) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH7 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH12 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (List Int)) (players)) = 3)) (PreH17 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH18 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  TT && emp 
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (77 = (Znth (0 : Int) result (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_return_wit_3 := by
  change canonical_solver_return_wit_3
  unfold canonical_solver_return_wit_3
  right
  pre_process
  have hi : i=1 := PreH1
  subst i
  have h1 := PreH11 PreH8
  have h2 := PreH6 PreH3
  have hs : Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [77] := Or.inr (Or.inl ⟨rfl,h2,h1⟩)
  Exists ([77] : List Int)
  entailer!

private noncomputable def canonical_solver_return_wit_4 : Prop :=
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i ≠ 1)) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH7 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH12 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (List Int)) (players)) = 3)) (PreH17 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH18 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (83 = (Znth (0 : Int) result (0 : Int))) ”
  &&  (naive_C_Rules.CharArray2.mixed_full g 3 16 game_mem)
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (i : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (i ≠ 1)) (PreH2 : (i ≠ (0 : Int))) (PreH3 : (retval_2 ≠ (0 : Int))) (PreH4 : ((0 : Int) <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int)))))) (PreH7 : ((retval_2 = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 2) 3)) (players) ((@List.nil Int))))))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : ((0 : Int) <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH12 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH13 : (i < 3)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (List Int)) (players)) = 3)) (PreH17 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH18 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH19 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH20 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  TT && emp 
|--
  EX result : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.Spec  ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))) result) ” &&
  “ (83 = (Znth (0 : Int) result (0 : Int))) ”
  &&  emp
)

theorem proof_of_solver_return_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_return_wit_4 := by
  change canonical_solver_return_wit_4
  unfold canonical_solver_return_wit_4
  right
  pre_process
  have hi : i=2 := by omega
  subst i
  have h1 := PreH11 PreH8
  have h2 := PreH6 PreH3
  have hs : Spec (Znth 0 players []) (Znth 1 players []) (Znth 2 players []) [83] := Or.inr (Or.inr (Or.inl ⟨rfl,h1,h2⟩))
  Exists ([83] : List Int)
  entailer!

private noncomputable def canonical_solver_partial_solve_wit_1_pure : Prop :=
  (
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) ,
forall (PreH1 : (i < 3)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (List Int)) (players)) = 3)) (PreH5 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH6 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH7 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray2.mixed_full g 3 16 game_mem)
|--
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ (i ≠ (Z.rem (i + 1) 3)) ” &&
  “ ((Z.rem (i + 1) 3) < 3) ” &&
  “ ((0 : Int) <= (Z.rem (i + 1) 3)) ”
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i < 3)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= 3)) (PreH6 : (((@Zlength (List Int)) (players)) = 3)) (PreH7 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH8 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray2.mixed_full g 3 16 game_mem)
|--
  “ ((0 : Int) <= (Z.rem (i + 1) 3)) ” &&
  “ ((Z.rem (i + 1) 3) < 3) ” &&
  “ (i ≠ (Z.rem (i + 1) 3)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ”
)


theorem proof_of_solver_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_partial_solve_wit_1_pure := by
  change canonical_solver_partial_solve_wit_1_pure
  unfold canonical_solver_partial_solve_wit_1_pure
  right
  pre_process
  have hrows : ∀ row, 0≤row ∧ row<3 →
      (((0<Zlength (Znth row players []) ∧ Zlength (Znth row players [])<16) ∧ Zlength (Znth row game_mem [])=16) ∧
      ∀ col, 0≤col ∧ col<Zlength (Znth row players []) → Znth col (Znth row game_mem []) none=some (Znth col (Znth row players []) 0)) ∧
      Znth (Zlength (Znth row players [])) (Znth row game_mem []) none=some 0 := by
    intro row hr
    have hd := PreH9 row hr
    have hn := gesture_nonempty _ (gesture_at players row hr PreH7)
    exact ⟨⟨⟨⟨hn,hd.1.1.1⟩,hd.1.1.2⟩,hd.1.2⟩,hd.2⟩
  have he : Z.rem (i+1) 3=(i+1)%3 := Int.tmod_eq_emod_of_nonneg (by omega)
  rw [he]
  entailer!

private noncomputable def canonical_solver_partial_solve_wit_2_pure : Prop :=
  (
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH5 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH6 : (i < 3)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (List Int)) (players)) = 3)) (PreH10 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH11 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH12 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (charArray2.mixed_full g 3 16 game_mem)
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ” &&
  “ (i ≠ (Z.rem (i + 2) 3)) ” &&
  “ ((Z.rem (i + 2) 3) < 3) ” &&
  “ ((0 : Int) <= (Z.rem (i + 2) 3)) ”
) ∨
(
forall (players : (List (List Int))) (game_mem : (List (List (Option Int)))) (g : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : ((0 : Int) <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((retval ≠ (0 : Int)) -> (Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int)))))) (PreH7 : ((retval = (0 : Int)) -> ¬((Beats ((@Znth (List Int)) (i) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (i + 1) 3)) (players) ((@List.nil Int))))))) (PreH8 : (i < 3)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= 3)) (PreH11 : (((@Zlength (List Int)) (players)) = 3)) (PreH12 : (Pre ((@Znth (List Int)) ((0 : Int)) (players) ((@List.nil Int))) ((@Znth (List Int)) (1) (players) ((@List.nil Int))) ((@Znth (List Int)) (2) (players) ((@List.nil Int))))) (PreH13 : (((@Zlength (List (Option Int))) (game_mem)) = 3)) (PreH14 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ¬(((Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 1) 3)) (players) ((@List.nil Int)))) ∧ (Beats ((@Znth (List Int)) (k) (players) ((@List.nil Int))) ((@Znth (List Int)) ((Z.rem (k + 2) 3)) (players) ((@List.nil Int)))))))) ,
  (charArray2.mixed_full g 3 16 game_mem)
  ** ((( &( "g" ) )) # Ptr |-> (g))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= (Z.rem (i + 2) 3)) ” &&
  “ ((Z.rem (i + 2) 3) < 3) ” &&
  “ (i ≠ (Z.rem (i + 2) 3)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < 3)) -> ((((((0 : Int) < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) ∧ (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))) < 16)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int)))))) = 16)) ∧ forall (col : Int), ((((0 : Int) <= col) ∧ (col < ((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int))))))) -> (((@Znth (Option Int)) (col) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (col) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))) ((0 : Int)))))))) ∧ (((@Znth (Option Int)) (((@Zlength Int) (((@Znth (List Int)) (row) (players) ((@List.nil Int)))))) (((@Znth (List (Option Int))) (row) (game_mem) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int)))))) ”
)


theorem proof_of_solver_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_goal.solver_partial_solve_wit_2_pure := by
  change canonical_solver_partial_solve_wit_2_pure
  unfold canonical_solver_partial_solve_wit_2_pure
  right
  pre_process
  have hrows : ∀ row, 0≤row ∧ row<3 →
      (((0<Zlength (Znth row players []) ∧ Zlength (Znth row players [])<16) ∧ Zlength (Znth row game_mem [])=16) ∧
      ∀ col, 0≤col ∧ col<Zlength (Znth row players []) → Znth col (Znth row game_mem []) none=some (Znth col (Znth row players []) 0)) ∧
      Znth (Zlength (Znth row players [])) (Znth row game_mem []) none=some 0 := by
    intro row hr
    have hd := PreH14 row hr
    have hn := gesture_nonempty _ (gesture_at players row hr PreH12)
    exact ⟨⟨⟨⟨hn,hd.1.1.1⟩,hd.1.1.2⟩,hd.1.2⟩,hd.2⟩
  have he : Z.rem (i+2) 3=(i+2)%3 := Int.tmod_eq_emod_of_nonneg (by omega)
  rw [he]
  entailer!
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_proof_manual
