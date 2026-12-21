import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_goal

set_option linter.unusedVariables false
set_option linter.style.nameCheck false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_goal SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2

private theorem shape_full (x n : Int) :
    intArray.full_shape x n |-- EX l : List Int, intArray.full x n l := by
  sep_apply (intArray.full_shape_to_full x n)
  Intros values
  Exists values
  cancel

private theorem undef_singleton (p : Int) :
    intArray.undef_full p 1 |-- (p # Int |->_) := by
  change intArray.undef_full p (0+1) |-- (p # Int |->_)
  rel_rw [intArray.undef_full_unfold p 0 ([] : List Int) (by omega)]
  simp only [Int.zero_add]
  rel_rw [intArray.undef_seg_empty p 1]
  entailer!
  all_goals try simp only [Int.zero_mul,Int.add_zero] at *
  all_goals first | assumption | exact naive_C_Rules.toContext.derivable1_refl _

theorem cell_to_singleton (p v : Int) :
    (p # Int |-> v) |-- intArray.full p 1 [v] := by
  rel_rw [intArray.full_unfold p 1 [] v,intArray.seg_empty p 1]
  entailer!
  all_goals try simp only [Int.zero_mul,Int.add_zero] at *
  all_goals first | assumption | exact naive_C_Rules.toContext.derivable1_refl _

private theorem singleton_to_cell (p : Int) (values : List Int) (h : Zlength values = 1) :
    intArray.full p 1 values |-- (p # Int |-> Znth 0 values 0) := by
  cases values with
  | nil => simp only [Zlength_nil] at h; omega
  | cons v tail =>
    have ht : tail = [] := by
      have hh : tail.length + 1 = 1 := Int.ofNat.inj h
      have hl : tail.length = 0 := by omega
      exact List.length_eq_zero_iff.mp hl
    subst tail
    rel_rw [intArray.full_unfold p 1 [] v,intArray.seg_empty p 1]
    simp only [Znth0_cons]
    entailer!
    all_goals try simp only [Int.zero_mul,Int.add_zero] at *
    all_goals first | assumption | exact naive_C_Rules.toContext.derivable1_refl _

theorem proof_of_feasible_entail_wit_1 : feasible_entail_wit_1 := by
  unfold feasible_entail_wit_1
  right
  intro rows old_bi old_bj n_pre m_pre x_pre rep_pre __default__List_Z PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  sep_apply (shape_full rep_pre 256)
  Intros reps
  prop_apply (intArray.full_Zlength rep_pre 256 reps)
  Intros_p hlen
  Exists reps
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first | assumption | omega | skip
    all_goals
      have hm : m_pre=1 ∨ m_pre=2 ∨ m_pre=3 ∨ m_pre=4 ∨ m_pre=5 ∨ m_pre=6 ∨ m_pre=7 ∨ m_pre=8 := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem proof_of_feasible_which_implies_wit_1 : feasible_which_implies_wit_1 := by
  unfold feasible_which_implies_wit_1
  left
  intro old_bi old_bj bi_pre bj_pre
  sep_apply (intArray.mixed_full_to_undef_full bi_pre 1 old_bi)
  sep_apply (intArray.mixed_full_to_undef_full bj_pre 1 old_bj)
  sep_apply (undef_singleton bi_pre)
  sep_apply (undef_singleton bj_pre)
  cancel

theorem proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 := by
  unfold solver_which_implies_wit_1
  left
  intro bi_pre bj_pre
  exact naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _
    (undef_singleton bi_pre) (undef_singleton bj_pre)

theorem proof_of_solver_which_implies_wit_2 : solver_which_implies_wit_2 := by
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold solver_which_implies_wit_2
  right
  Exists ([none] : List (Option Int)) ([none] : List (Option Int))
  split_pure_spatial
  · have singleton (p : Int) : (p # Int |->_) |-- intArray.mixed_full p 1 [none] := by
      have hs := intArray.mixed_seg_single p 0 none
      change ((p + 0 * 4) # Int |->_) |-- intArray.mixed_full p 1 [none] at hs
      simpa only [Int.zero_mul, Int.add_zero] using hs
    sep_apply_right (singleton (&("ci")))
    sep_apply_right (singleton (&("cj")))
    LLM_pre_process (assumption)
  · split_pures <;> dump_pre_spatial <;> rfl

theorem proof_of_solver_which_implies_wit_3_split_goal_spatial : solver_which_implies_wit_3_split_goal_spatial := by
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  intro bi_pre bj_pre ci_values cj_values old_is old_js PreH1 PreH2 PreH3 PreH4
  sep_apply (singleton_to_cell (&("ci")) ci_values PreH1)
  sep_apply (singleton_to_cell (&("cj")) cj_values PreH2)
  sep_apply (singleton_to_cell bi_pre old_is PreH3)
  sep_apply (singleton_to_cell bj_pre old_js PreH4)
  cancel

theorem proof_of_solver_which_implies_wit_3 : solver_which_implies_wit_3 := by
  unfold solver_which_implies_wit_3
  right
  intro bi_pre bj_pre ci_values cj_values old_is old_js PreH1 PreH2 PreH3 PreH4
  exact proof_of_solver_which_implies_wit_3_split_goal_spatial bi_pre bj_pre ci_values cj_values old_is old_js PreH1 PreH2 PreH3 PreH4

theorem proof_of_solver_which_implies_wit_4 : solver_which_implies_wit_4 := by
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold solver_which_implies_wit_4
  left
  intro ci_values cj_values
  sep_apply (intArray.mixed_full_to_undef_full (&("ci")) 1 ci_values)
  sep_apply (intArray.mixed_full_to_undef_full (&("cj")) 1 cj_values)
  sep_apply (undef_singleton (&("ci")))
  sep_apply (undef_singleton (&("cj")))
  cancel

theorem proof_of_solver_which_implies_wit_5 : solver_which_implies_wit_5 := by
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold solver_which_implies_wit_5
  right
  intro bi_pre bj_pre bi_values bj_values
  prop_apply (intArray.full_Zlength bi_pre 1 bi_values)
  Intros_p hbi
  prop_apply (intArray.full_Zlength bj_pre 1 bj_values)
  Intros_p hbj
  Exists (bi_values.map some) (bj_values.map some)
  split_pure_spatial
  · sep_apply (intArray.full_to_mixed_full bi_pre 1 bi_values)
    sep_apply (intArray.full_to_mixed_full bj_pre 1 bj_values)
    cancel
  · split_pures <;> dump_pre_spatial
    · simpa only [Zlength,List.length_map] using hbi
    · simpa only [Zlength,List.length_map] using hbj

private theorem matrix_cell_restore (a n m i j : Int) (rows : List (List Int)) (defaultRow : List Int)
    (hn : n = Zlength rows) (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < m) :
    ((a + (i*m+j)*sizeof(INT)) # Int |-> Znth j (Znth i rows defaultRow) 0)
    ** intArray.missing_i (a+i*m*sizeof(INT)) j 0 m (Znth i rows defaultRow)
    ** intArray2.missing_i a i 0 n m rows |-- intArray2.full a n m rows := by
  rw [Znth_indep rows i defaultRow [] (by omega)]
  have ha : a+(i*m+j)*sizeof(INT) = (a+i*m*sizeof(INT))+j*sizeof(INT) := by ring
  rw [ha]
  sep_apply (intArray.missing_i_merge_to_full (a+i*m*sizeof(INT)) j m
    (Znth j (Znth i rows []) (0 : Int)) (Znth i rows []) hj)
  simp only [replace_Znth_Znth]
  change (intArray.full (intArray2.row_addr a m i) m (Znth i rows []) **
    intArray2.missing_i a i 0 n m rows) |-- intArray2.full a n m rows
  simpa only [replace_Znth_Znth] using
    (intArray2.missing_i_merge_to_full a i n m rows (Znth i rows []) hi)

theorem proof_of_feasible_entail_wit_5_1_split_goal_spatial : feasible_entail_wit_5_1_split_goal_spatial := by
  intro rows old_bi old_bj a_pre n_pre m_pre x_pre reps_2 full i j mask __default__List_Z PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  exact matrix_cell_restore a_pre n_pre m_pre i j rows __default__List_Z PreH12 ⟨PreH19,PreH20⟩ ⟨PreH21,PreH4⟩

theorem proof_of_feasible_entail_wit_5_2_split_goal_spatial : feasible_entail_wit_5_2_split_goal_spatial := by
  intro rows old_bi old_bj a_pre n_pre m_pre x_pre reps_2 full i j mask __default__List_Z PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30
  exact matrix_cell_restore a_pre n_pre m_pre i j rows __default__List_Z PreH12 ⟨PreH19,PreH20⟩ ⟨PreH21,PreH4⟩

theorem proof_of_feasible_safety_wit_14 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_goal.feasible_safety_wit_14 := by
  intro rows old_bi old_bj a n m x rep bi bj reps full_2 i j mask __default h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
  have hlo : 0 ≤ i * m := mul_nonneg h16 (by omega)
  have hhi : i * m ≤ 300000 * 8 := mul_le_mul (by omega) h6 (by omega) (by decide)
  split_pures <;> dump_pre_spatial <;> simp only [INT_MIN, INT_MAX] <;> omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial

/- Recursively audit all ten source Qed and the public singleton helper. -/
run_cmd do
  let proved := #[
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_feasible_entail_wit_1,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_feasible_which_implies_wit_1,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_solver_which_implies_wit_1,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_solver_which_implies_wit_2,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_solver_which_implies_wit_3_split_goal_spatial,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_solver_which_implies_wit_3,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_solver_which_implies_wit_4,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_solver_which_implies_wit_5,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_feasible_entail_wit_5_1_split_goal_spatial,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.proof_of_feasible_entail_wit_5_2_split_goal_spatial,
    ``SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_manual_spatial.cell_to_singleton
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut allAxioms : Array Lean.Name := #[]
  for decl in proved do
    let axioms ← Lean.collectAxioms decl
    if axioms.contains ``sorryAx then
      throwError "unproved dependency in {decl}"
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unexpected additional axiom {axiomName} in {decl}"
      unless allAxioms.contains axiomName do
        allAxioms := allAxioms.push axiomName
  Lean.logInfo m!"Audited {proved.size} space declarations (10 source Qed and cell_to_singleton): no sorryAx. Existing axioms: {allAxioms}"
