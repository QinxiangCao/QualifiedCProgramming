import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.union_find_err_rel_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib

open MonadLib
open scoped MonadNotation
private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl
private noncomputable abbrev intArray := naive_C_Rules.IntArray

private theorem write_bind_step {A : Type} (s : uf_state) (x y : Int)
    (c : Unit → program uf_state A) (X : A → uf_state → Prop)
    (h : safeExec (Eq s) (MonadErr.bind (write_parent x y) c) X) :
    safeExec (Eq (set_parent_state x y s)) (c ()) X := by
  rcases h with ⟨s', he, hs⟩
  subst s'
  have h1 := (wp_bind _ _ _ _).mp hs
  have h2 := (wp_bind _ _ _ _).mp h1
  have h3 := ((wp_assertS _ _ _).mp h2).2
  exact ⟨_, rfl, (wp_update' _ _ _).mp h3 _ rfl⟩

private theorem write_step (s : uf_state) (x y : Int) (X : Unit → uf_state → Prop)
    (h : safeExec (Eq s) (write_parent x y) X) :
    safeExec (Eq (set_parent_state x y s)) (MonadErr.ret ()) X := by
  rcases h with ⟨s', he, hs⟩
  subst s'
  have h1 := (wp_bind _ _ _ _).mp hs
  have h2 := ((wp_assertS _ _ _).mp h1).2
  exact ⟨_, rfl, (wp_ret _ _ _).mpr ((wp_update' _ _ _).mp h2 _ rfl)⟩

private theorem bump_step (s : uf_state) (x : Int) (X : Unit → uf_state → Prop)
    (h : safeExec (Eq s) (bump_rank x) X) :
    safeExec (Eq (inc_rank_state x s)) (MonadErr.ret ()) X := by
  rcases h with ⟨s', he, hs⟩
  subst s'
  have h1 := (wp_bind _ _ _ _).mp hs
  have h2 := ((wp_assertS _ _ _).mp h1).2
  exact ⟨_, rfl, (wp_ret _ _ _).mpr ((wp_update' _ _ _).mp h2 _ rfl)⟩

theorem proof_of_uf_find_c_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_entail_wit_1_split_goal_1 := by
  pre_process
  rw [← uf_state_of_parent_read n ps rs x (by omega)]
  exact find_read_safe__find_steps _ _ _ PreH5

theorem proof_of_uf_find_c_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_entail_wit_2_split_goal_1 := by
  pre_process
  unfold uf_find_after_read at PreH7
  err_safe_choice_r PreH7
  exact PreH7

theorem proof_of_uf_find_c_entail_wit_2_split_goal_2 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_entail_wit_2_split_goal_2 := by
  pre_process
  unfold uf_find_after_read at PreH7
  err_safe_choice_r PreH7
  exact (find_bind_valid__find_steps _ _ _ _ PreH7).2

theorem proof_of_uf_find_c_entail_wit_2_split_goal_3 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_entail_wit_2_split_goal_3 := by
  pre_process
  unfold uf_find_after_read at PreH7
  err_safe_choice_r PreH7
  exact (find_bind_valid__find_steps _ _ _ _ PreH7).1

theorem proof_of_uf_find_c_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_return_wit_2_split_goal_1 := by
  pre_process
  unfold uf_find_after_read at PreH7
  err_safe_choice_l PreH7
  exact PreH7

theorem proof_of_uf_union_c_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_1_split_goal_1 := by
  pre_process

theorem proof_of_uf_union_c_entail_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_4_split_goal_1 := by
  pre_process
  unfold applyf uf_union_after_find_y at PreH8
  err_safe_choice_l PreH8
  exact PreH8

theorem proof_of_uf_union_c_entail_wit_5_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_5_split_goal_1 := by
  pre_process
  unfold applyf uf_union_after_find_y at PreH8
  err_safe_choice_r PreH8
  rcases PreH8 with ⟨s, he, hs⟩
  subst s
  have h1 := (wp_bind _ _ _ _).mp hs
  have h2 := (wp_bind _ _ _ _).mp h1
  have h3 := ((wp_assertS _ _ _).mp h2).2
  have h4 := (wp_get' _ _ _).mp h3 (Znth rx rs2 0)
    (uf_state_of_rank_read n ps2 rs2 rx (by omega)).symm
  exact ⟨_, rfl, h4⟩

theorem proof_of_uf_union_c_entail_wit_6_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_6_split_goal_1 := by
  pre_process
  rcases PreH9 with ⟨s, he, hs⟩
  subst s
  have h1 := (wp_bind _ _ _ _).mp hs
  have h2 := (wp_bind _ _ _ _).mp h1
  have h3 := ((wp_assertS _ _ _).mp h2).2
  have h4 := (wp_get' _ _ _).mp h3 (Znth ry rs2 0)
    (uf_state_of_rank_read n ps2 rs2 ry (by omega)).symm
  exact ⟨_, rfl, h4⟩

theorem proof_of_uf_union_c_partial_solve_wit_2_pure_split_goal_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_partial_solve_wit_2_pure_split_goal_1 := by
  pre_process

theorem proof_of_uf_find_c_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_entail_wit_1 := by
  right
  intro ps rs X n x PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  repeat' first
    | exact proof_of_uf_find_c_entail_wit_1_split_goal_1 ps rs X n x PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_uf_find_c_entail_wit_1_split_goal_1 ps rs X n x PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_uf_find_c_entail_wit_1_split_goal_1 ps rs X n x PreH1 PreH2 PreH3 PreH4 PreH5
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_find_c_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_entail_wit_2 := by
  right
  intro ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_uf_find_c_entail_wit_2_split_goal_1 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_uf_find_c_entail_wit_2_split_goal_1 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_uf_find_c_entail_wit_2_split_goal_1 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact proof_of_uf_find_c_entail_wit_2_split_goal_2 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_uf_find_c_entail_wit_2_split_goal_2 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_uf_find_c_entail_wit_2_split_goal_2 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact proof_of_uf_find_c_entail_wit_2_split_goal_3 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_uf_find_c_entail_wit_2_split_goal_3 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_uf_find_c_entail_wit_2_split_goal_3 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_find_c_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_entail_wit_4 := by
  unfold union_find_err_rel_goal.uf_find_c_entail_wit_4
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength parent n (replace_Znth x r ps1))
  Intros_p hlen
  rw [Zlength_replace_Znth] at hlen
  have hw := find_write_safe__find_steps _ x r X PreH8
  rw [uf_state_of_set_parent_replace n ps1 rs x r (by omega) hlen] at hw
  Exists ps1
  entailer!

theorem proof_of_uf_find_c_return_wit_2 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_return_wit_2 := by
  right
  intro ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_uf_find_c_return_wit_2_split_goal_1 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_uf_find_c_return_wit_2_split_goal_1 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_uf_find_c_return_wit_2_split_goal_1 ps rs X n x p PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_union_c_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_1 := by
  right
  intro ps rs X n x y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
  repeat' first
    | exact proof_of_uf_union_c_entail_wit_1_split_goal_1 ps rs X n x y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs
    | exact (proof_of_uf_union_c_entail_wit_1_split_goal_1 ps rs X n x y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 state hs).2
    | exact proof_of_uf_union_c_entail_wit_1_split_goal_1 ps rs X n x y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_union_c_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_4 := by
  right
  intro X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  repeat' first
    | exact proof_of_uf_union_c_entail_wit_4_split_goal_1 X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
    | exact (proof_of_uf_union_c_entail_wit_4_split_goal_1 X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs).2
    | exact proof_of_uf_union_c_entail_wit_4_split_goal_1 X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_union_c_entail_wit_5 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_5 := by
  right
  intro X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
  repeat' first
    | exact proof_of_uf_union_c_entail_wit_5_split_goal_1 X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs
    | exact (proof_of_uf_union_c_entail_wit_5_split_goal_1 X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 state hs).2
    | exact proof_of_uf_union_c_entail_wit_5_split_goal_1 X n rx ry ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_union_c_entail_wit_6 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_6 := by
  right
  intro X n rx ry rx_rank ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  repeat' first
    | exact proof_of_uf_union_c_entail_wit_6_split_goal_1 X n rx ry rx_rank ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
    | exact (proof_of_uf_union_c_entail_wit_6_split_goal_1 X n rx ry rx_rank ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs).2
    | exact proof_of_uf_union_c_entail_wit_6_split_goal_1 X n rx ry rx_rank ps2 rs2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_union_c_entail_wit_7 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_7 := by
  unfold union_find_err_rel_goal.uf_union_c_entail_wit_7
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength parent n (replace_Znth ry rx ps2))
  Intros_p hlen
  rw [Zlength_replace_Znth] at hlen
  unfold uf_union_after_rank_ry at PreH11
  err_safe_choice_l PreH11
  have hw := write_step _ ry rx X PreH11
  rw [uf_state_of_set_parent_replace n ps2 rs2 ry rx (by omega) hlen] at hw
  Exists ps2 rs2
  entailer!

theorem proof_of_uf_union_c_entail_wit_8 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_8 := by
  unfold union_find_err_rel_goal.uf_union_c_entail_wit_8
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength parent n (replace_Znth rx ry ps2))
  Intros_p hlen
  rw [Zlength_replace_Znth] at hlen
  unfold uf_union_after_rank_ry at PreH12
  err_safe_choice_r PreH12
  err_safe_choice_l PreH12
  have hw := write_step _ rx ry X PreH12
  rw [uf_state_of_set_parent_replace n ps2 rs2 rx ry (by omega) hlen] at hw
  Exists ps2 rs2
  entailer!

theorem proof_of_uf_union_c_entail_wit_9 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_9 := by
  unfold union_find_err_rel_goal.uf_union_c_entail_wit_9
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength parent n (replace_Znth rx ry ps2))
  Intros_p hlen
  rw [Zlength_replace_Znth] at hlen
  have heq : rx_rank = ry_rank := by omega
  unfold uf_union_after_rank_ry at PreH12
  err_safe_choice_r PreH12
  err_safe_choice_r PreH12
  have hw := write_bind_step _ rx ry (fun _ => bump_rank ry) X PreH12
  rw [uf_state_of_set_parent_replace n ps2 rs2 rx ry (by omega) hlen] at hw
  have hb := bump_rank_bound__union_updates n (replace_Znth rx ry ps2) rs2 ry X (by omega) hw
  Exists ps2 rs2
  entailer!

theorem proof_of_uf_union_c_entail_wit_10 : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_entail_wit_10 := by
  unfold union_find_err_rel_goal.uf_union_c_entail_wit_10
  simp only [array_context_eq]
  left
  pre_process
  prop_apply (intArray.full_Zlength rank n (replace_Znth ry (ry_rank+1) rs2))
  Intros_p hlen
  rw [Zlength_replace_Znth] at hlen
  have hw := bump_step _ ry X PreH9
  rw [uf_state_of_inc_rank_replace n (replace_Znth rx ry ps2) rs2 ry (by omega) hlen, ← PreH7] at hw
  Exists ps2 rs2
  entailer!

theorem proof_of_uf_union_c_partial_solve_wit_2_pure : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_partial_solve_wit_2_pure := by
  right
  intro X n parent rank x y rx ps1 rs1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
  repeat' first
    | exact proof_of_uf_union_c_partial_solve_wit_2_pure_split_goal_1 X n parent rank x y rx ps1 rs1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
    | exact (proof_of_uf_union_c_partial_solve_wit_2_pure_split_goal_1 X n parent rank x y rx ps1 rs1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs).2
    | exact proof_of_uf_union_c_partial_solve_wit_2_pure_split_goal_1 X n parent rank x y rx ps1 rs1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_uf_union_c_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_union_c_low_level_spec_entail_high_level_spec := by
  pre_process
  have hb : safeExec (Eq (uf_state_of n ps rs)) (uf_union x y)
      (fun _ s => ∃ repr', uf_abstract s repr' ∧ merge (valid s) repr_of x y repr') := by
    apply uf_hoare_safe__abstract_specs _ _ _ _ (uf_union_correct x y repr_of)
    exact ⟨by assumption, (by change 0 <= x ∧ x < n; omega), (by change 0 <= y ∧ y < n; omega)⟩
  Exists ps rs (fun (_ : Unit) s => ∃ repr', uf_abstract s repr' ∧ merge (valid s) repr_of x y repr')
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros ps1 rs1
  have hp : ∃ repr', uf_abstract (uf_state_of n ps1 rs1) repr' ∧
      merge (valid (uf_state_of n ps1 rs1)) repr_of x y repr' := by
    apply uf_return_post__abstract_specs () (uf_state_of n ps1 rs1)
      (fun _ s => ∃ repr', uf_abstract s repr' ∧ merge (valid s) repr_of x y repr')
    assumption
  rcases hp with ⟨repr', ha, hm⟩
  Exists ps1 rs1 repr'
  entailer!

theorem proof_of_uf_find_c_low_level_spec_entail_low_level_spec_aux : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_low_level_spec_entail_low_level_spec_aux := by
  pre_process
  have hb : safeExec (Eq (uf_state_of n ps rs)) (uf_find x)
      (fun retval s => safeExec (Eq s) (c retval) X) := by
    have h : safeExec (Eq (uf_state_of n ps rs)) (MonadErr.bind (uf_find x) c) X := by assumption
    rcases h with ⟨s, he, hw⟩
    refine ⟨s, he, wp_conseq _ _ _ ?_ s ((wp_bind _ _ _ _).mp hw)⟩
    intro retval st hwp
    exact ⟨st, rfl, hwp⟩
  Exists ps rs (fun retval s => safeExec (Eq s) (c retval) X)
  entailer!
  apply Automation.allp_right_rule
  intro retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros ps1
  have hp : safeExec (Eq (uf_state_of n ps1 rs)) (c retval) X := by
    apply uf_return_post__abstract_specs retval (uf_state_of n ps1 rs)
      (fun retval s => safeExec (Eq s) (c retval) X)
    assumption
  Exists ps1
  entailer!

theorem proof_of_uf_find_c_low_level_spec_entail_high_level_spec : SimpleC.EE.QCP_demos_LLM.union_find_err_rel_goal.uf_find_c_low_level_spec_entail_high_level_spec := by
  pre_process
  have hb : safeExec (Eq (uf_state_of n ps rs)) (uf_find x)
      (fun retval s => retval = repr_of x ∧ uf_abstract s repr_of) := by
    apply uf_hoare_safe__abstract_specs _ _ _ _ (uf_find_correct x repr_of)
    exact ⟨by assumption, by change 0 <= x ∧ x < n; omega⟩
  Exists ps rs (fun retval s => retval = repr_of x ∧ uf_abstract s repr_of)
  entailer!
  apply Automation.allp_right_rule
  intro retval
  apply Automation.apply_sepcon_adjoint_rule
  Intros ps1
  have hp : retval = repr_of x ∧ uf_abstract (uf_state_of n ps1 rs) repr_of := by
    apply uf_return_post__abstract_specs retval (uf_state_of n ps1 rs)
      (fun retval s => retval = repr_of x ∧ uf_abstract s repr_of)
    assumption
  Exists ps1
  entailer!

end SimpleC.EE.QCP_demos_LLM.union_find_err_rel_proof_manual
