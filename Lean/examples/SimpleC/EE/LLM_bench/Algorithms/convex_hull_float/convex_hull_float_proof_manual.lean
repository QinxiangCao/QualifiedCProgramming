import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_proof_lib
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]


open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic SimpleC.SL.FloatLib
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_proof_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩

theorem proof_of_andrew_build_from_sorted_safety_wit_41 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_41 := by
  LLM_pre_process (omega)
  all_goals (split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega)

theorem proof_of_andrew_build_from_sorted_safety_wit_43 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_43 := by
  LLM_pre_process (omega)
  all_goals (split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega)

theorem proof_of_andrew_build_from_sorted_safety_wit_59 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_59 := by
  LLM_pre_process (omega)
  all_goals (split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega)

theorem proof_of_andrew_build_from_sorted_safety_wit_61 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_61 := by
  LLM_pre_process (omega)
  all_goals (split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega)

theorem proof_of_andrew_build_from_sorted_safety_wit_63 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_63 := by
  LLM_pre_process (omega)
  all_goals (split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega)

theorem proof_of_andrew_build_from_sorted_safety_wit_65 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_65 := by
  LLM_pre_process (omega)
  all_goals (split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega)

theorem proof_of_andrew_build_from_sorted_safety_wit_67 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_67 := by
  LLM_pre_process (omega)
  all_goals (split_pures <;> dump_pre_spatial <;> simp only [INT_MAX, INT_MIN] <;> omega)

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem proof_of_point_cmp_xy_safety_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_1
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cmp_xy_safety_wit_4 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_4
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cmp_xy_safety_wit_6 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_6
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cmp_xy_safety_wit_9 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_safety_wit_9
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cmp_xy_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_1
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  cases hx : fp32_compare ax bx with
  | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at * <;> contradiction
  | some c =>
    cases c <;> simp only [pointf_cmp_xy,pointf_mk,fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at *
    all_goals try entailer!
    all_goals
      cases hy : fp32_compare ay b_y with
      | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> contradiction
      | some d => cases d <;> simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> entailer!

theorem proof_of_point_cmp_xy_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_2
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  cases hx : fp32_compare ax bx with
  | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at * <;> contradiction
  | some c =>
    cases c <;> simp only [pointf_cmp_xy,pointf_mk,fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at *
    all_goals try entailer!
    all_goals
      cases hy : fp32_compare ay b_y with
      | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> contradiction
      | some d => cases d <;> simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> entailer!

theorem proof_of_point_cmp_xy_return_wit_3 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_3
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7
  cases hx : fp32_compare ax bx with
  | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at * <;> contradiction
  | some c =>
    cases c <;> simp only [pointf_cmp_xy,pointf_mk,fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at *
    all_goals try entailer!
    all_goals
      cases hy : fp32_compare ay b_y with
      | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> contradiction
      | some d => cases d <;> simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> entailer!

theorem proof_of_point_cmp_xy_return_wit_4 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_4
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5 PreH6
  cases hx : fp32_compare ax bx with
  | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at * <;> contradiction
  | some c =>
    cases c <;> simp only [pointf_cmp_xy,pointf_mk,fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at *
    all_goals try entailer!
    all_goals
      cases hy : fp32_compare ay b_y with
      | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> contradiction
      | some d => cases d <;> simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> entailer!

theorem proof_of_point_cmp_xy_return_wit_5 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cmp_xy_return_wit_5
  right
  intro ax ay bx b_y PreH1 PreH2 PreH3 PreH4 PreH5
  cases hx : fp32_compare ax bx with
  | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at * <;> contradiction
  | some c =>
    cases c <;> simp only [pointf_cmp_xy,pointf_mk,fp32_le,fp32_ge,fp32_lt,fp32_gt,hx] at *
    all_goals try entailer!
    all_goals
      cases hy : fp32_compare ay b_y with
      | none => simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> contradiction
      | some d => cases d <;> simp only [fp32_le,fp32_ge,fp32_lt,fp32_gt,hy] at * <;> entailer!

theorem proof_of_point_cross_safety_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_1
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cross_safety_wit_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_2
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cross_safety_wit_3 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_3
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cross_safety_wit_4 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_4
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cross_safety_wit_5 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_5
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cross_safety_wit_6 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_6
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cross_safety_wit_7 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_safety_wit_7
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_point_cross_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.point_cross_return_wit_1
  right
  intro ax ay bx b_y cx cy PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  simp only [pointf_get_x,pointf_get_y,pointf_mk,pointf_cross] at *
  entailer!

theorem proof_of_swap_points_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.swap_points_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.swap_points_return_wit_1
  right
  intro l n i j d hi hn hj hjn hlen
  have hdi:=Znth_indep l i d default_pointf (by omega)
  have hdj:=Znth_indep l j d default_pointf (by omega)
  entailer!
  apply pointf_list_ext _ _ d
  · simp only [pointf_swap,Zlength_replace_Znth]
  · intro k hk
    simp only [Zlength_replace_Znth] at hk
    unfold pointf_swap
    by_cases hij:i=j <;> by_cases hki:k=i <;> by_cases hkj:k=j
    all_goals try omega
    all_goals subst_vars
    all_goals simp (disch := (try simp only [Zlength_replace_Znth]);omega) only [*,pointf_Znth_replace,
      if_pos,if_neg,ite_true,ite_false,pointf_get_x,pointf_get_y,pointf_mk]
    all_goals try rfl
    all_goals split_ifs <;> try omega
    all_goals try simp (disch := (try simp only [Zlength_replace_Znth]);omega) only [*,pointf_Znth_replace,if_pos,if_neg,ite_true,ite_false,pointf_get_x,pointf_get_y,pointf_mk]
    all_goals try rfl


theorem proof_of_partition_xy_points_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_1
  right
  intro l n lo hi d h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hf:=pointsf_finite_Znth l hi ((pointf_finite_fields l).mpr ⟨h7,h8⟩) (by omega)
  have hfx:=hf.1
  have hfy:=hf.2
  have hd:=Znth_indep l hi d default_pointf (by omega)
  have hinv:=pointf_partition_init l lo hi
  simp only [pointf_get_x,pointf_get_y,pointf_mk,hd]
  entailer!


theorem proof_of_partition_xy_points_entail_wit_2_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_2_1
  right
  intro l n low high cur i j pivot_x pivot_y retval d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  have hd:=Znth_indep cur j d default_pointf (by omega)
  have hcmp:pointf_cmp_xy (Znth j cur default_pointf) (pointf_mk pivot_x pivot_y)≤0 := by
    simpa only [PreH3,pointf_get_x,pointf_get_y,pointf_mk,hd] using PreH2
  have hinv:=pointf_partition_step_le l cur low high i j (pointf_mk pivot_x pivot_y) (by omega) (by omega) (by omega) (by omega) (by omega) PreH21 hcmp
  have hp:=pointf_swap_permutation cur (i+1) j (by omega) (by omega)
  have hf:=pointsf_finite_permutation cur _ hp ((pointf_finite_fields cur).mpr ⟨PreH16,PreH17⟩)
  rcases (pointf_finite_fields _).mp hf with ⟨hfx,hfy⟩
  have hcross:=fun a b c (hm:(In a (pointf_swap cur (i+1) j) ∧ In b (pointf_swap cur (i+1) j)) ∧ In c (pointf_swap cur (i+1) j)) =>
    PreH18 a b c ⟨⟨hp.mem_iff.mpr hm.1.1,hp.mem_iff.mpr hm.1.2⟩,hp.mem_iff.mpr hm.2⟩
  have hlen:Zlength (pointf_swap cur (i+1) j)=n := by rw [pointf_swap_length,PreH13]
  have heq:Znth high (pointf_swap cur (i+1) j) d=Znth high cur d := by
    rw [Znth_indep _ high d default_pointf (by omega),Znth_indep cur high d default_pointf (by omega)]
    exact pointf_swap_other cur (i+1) j high (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [heq]
  entailer!


theorem proof_of_partition_xy_points_entail_wit_2_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_2_2
  right
  intro l n low high cur i j pivot_x pivot_y retval d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
  have hd:=Znth_indep cur j d default_pointf (by omega)
  have hcmp:pointf_cmp_xy (Znth j cur default_pointf) (pointf_mk pivot_x pivot_y)≤0 := by
    simpa only [PreH3,pointf_get_x,pointf_get_y,pointf_mk,hd] using PreH2
  have hinv:=pointf_partition_step_le l cur low high i j (pointf_mk pivot_x pivot_y) (by omega) (by omega) (by omega) (by omega) (by omega) PreH21 hcmp
  rw [←PreH1,pointf_swap_same] at hinv
  entailer!


theorem proof_of_partition_xy_points_entail_wit_2_3 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_2_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_entail_wit_2_3
  right
  intro l n low high cur i j pivot_x pivot_y retval d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  have hd:=Znth_indep cur j d default_pointf (by omega)
  have hf:=pointsf_finite_Znth cur j ((pointf_finite_fields cur).mpr ⟨PreH15,PreH16⟩) (by omega)
  have hcmp:0<pointf_cmp_xy (Znth j cur default_pointf) (pointf_mk pivot_x pivot_y) := by
    simpa only [PreH2,pointf_get_x,pointf_get_y,pointf_mk,hd] using PreH1
  have hflip:=pointf_cmp_xy_gt_flip _ _ hf ⟨PreH18,PreH19⟩ hcmp
  have hinv:=pointf_partition_step_gt l cur low high i j (pointf_mk pivot_x pivot_y) (by omega) (by omega) (by omega) (by omega) (by omega) PreH20 hflip
  entailer!


theorem proof_of_partition_xy_points_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_return_wit_1
  right
  intro l n low high cur i j pivot_x pivot_y d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  have hj:j=high := by omega
  subst j
  have hpart:=pointf_partition_final l cur low high i (pointf_mk pivot_x pivot_y) (by omega) (by omega) (by omega) (by omega) PreH19
  have hp:=PreH19.1.trans (pointf_swap_permutation cur (i+1) high (by omega) (by omega))
  have hs:=pointf_same_outside_range_swap l cur low high (i+1) high PreH19.2.1 (by omega) (by omega) (by omega) (by omega)
  entailer!


theorem proof_of_partition_xy_points_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_return_wit_2
  right
  intro l n low high cur i j pivot_x pivot_y d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
  have hj:j=high := by omega
  subst j
  have hpart:=pointf_partition_final l cur low high i (pointf_mk pivot_x pivot_y) (by omega) (by omega) (by omega) (by omega) PreH19
  have hp:=PreH19.1.trans (pointf_swap_permutation cur (i+1) high (by omega) (by omega))
  have hs:=pointf_same_outside_range_swap l cur low high (i+1) high PreH19.2.1 (by omega) (by omega) (by omega) (by omega)
  rw [←PreH1,pointf_swap_same] at hpart hp hs
  entailer!


theorem proof_of_partition_xy_points_partial_solve_wit_5_pure : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_partial_solve_wit_5_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.partition_xy_points_partial_solve_wit_5_pure
  right
  intro l pts n low high cur i j pivot_x pivot_y d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  have hf:=pointsf_finite_Znth cur j ((pointf_finite_fields cur).mpr ⟨PreH23,PreH24⟩) (by omega)
  rw [←Znth_indep cur j d default_pointf (by omega)] at hf
  rcases hf with ⟨hfx,hfy⟩
  simp only [pointf_get_x,pointf_get_y,pointf_mk]
  entailer!


theorem proof_of_quicksort_xy_points_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_1
  right
  intro l n left right retval out out_2 out_3 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  have hp:=PreH11.trans (PreH5.trans PreH1)
  have hl0:=PreH12.1
  have hl1:=PreH6.1
  have hl2:=PreH2.1
  have hf:=pointsf_finite_permutation l out_3 hp ((pointf_finite_fields l).mpr ⟨PreH21,PreH22⟩)
  have hpart1:=pointf_partition_preserved_left out out_2 left right retval PreH5 PreH6 PreH17 (by omega) PreH13
  have hpart2:=pointf_partition_preserved_right out_2 out_3 left right retval PreH1 PreH2 PreH17 (by omega) hpart1
  have he:=(pointf_same_outside_range_unfold out_2 out_3 (retval+1) right).mp PreH2
  have hleft:=pointf_xy_sorted_range_ext out_2 out_3 left (retval-1) (by intro k hk;exact (he.2 k (by omega) (by omega)).symm) PreH7
  have hsorted:=pointf_xy_sorted_range_from_partition out_3 left right retval hf PreH17 (by omega) hpart2 hleft PreH3
  have hs1:=pointf_same_outside_range_weaken out out_2 left (retval-1) left right (le_refl _) (by omega) PreH6
  have hs2:=pointf_same_outside_range_weaken out_2 out_3 (retval+1) right left right (by omega) (le_refl _) PreH2
  have hs:=pointf_same_outside_range_trans l out out_3 left right PreH12 (pointf_same_outside_range_trans out out_2 out_3 left right hs1 hs2)
  entailer!


theorem proof_of_quicksort_xy_points_return_wit_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_2
  right
  intro l n left right retval out out_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  have hp:=PreH8.trans PreH1
  have hl0:=PreH9.1
  have hl1:=PreH2.1
  have hf:=pointsf_finite_permutation l out_2 hp ((pointf_finite_fields l).mpr ⟨PreH18,PreH19⟩)
  have hpart:=pointf_partition_preserved_right out out_2 left right retval PreH1 PreH2 PreH14 (by omega) PreH10
  have hleft:=pointf_xy_sorted_range_base out_2 left (retval-1) hf PreH14 (by omega) (by omega)
  have hsorted:=pointf_xy_sorted_range_from_partition out_2 left right retval hf PreH14 (by omega) hpart hleft PreH3
  have hs1:=pointf_same_outside_range_weaken out out_2 (retval+1) right left right (by omega) (le_refl _) PreH2
  have hs:=pointf_same_outside_range_trans l out out_2 left right PreH9 hs1
  entailer!


theorem proof_of_quicksort_xy_points_return_wit_3 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_3
  right
  intro l n left right retval out out_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
  have hp:=PreH8.trans PreH2
  have hl0:=PreH9.1
  have hl1:=PreH3.1
  have hf:=pointsf_finite_permutation l out_2 hp ((pointf_finite_fields l).mpr ⟨PreH18,PreH19⟩)
  have hpart:=pointf_partition_preserved_left out out_2 left right retval PreH2 PreH3 PreH14 (by omega) PreH10
  have hright:=pointf_xy_sorted_range_base out_2 (retval+1) right hf (by omega) (by omega) (by omega)
  have hsorted:=pointf_xy_sorted_range_from_partition out_2 left right retval hf PreH14 (by omega) hpart PreH4 hright
  have hs1:=pointf_same_outside_range_weaken out out_2 left (retval-1) left right (le_refl _) (by omega) PreH3
  have hs:=pointf_same_outside_range_trans l out out_2 left right PreH9 hs1
  entailer!


theorem proof_of_quicksort_xy_points_return_wit_4 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_return_wit_4
  right
  intro l n left right PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have hp:pointf_permutation l l:=List.Perm.refl _
  have hs:=pointf_same_outside_range_refl l left right
  have hsorted:=pointf_xy_sorted_range_base l left right ((pointf_finite_fields l).mpr ⟨PreH8,PreH9⟩) PreH4 (by omega) PreH1
  entailer!


theorem proof_of_quicksort_xy_points_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_partial_solve_wit_2_pure
  right
  intro l pts n left right retval out PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hp:pointf_permutation l out:=PreH12
  have hlen:Zlength out=n := by
    have he:=hp.length_eq
    change (out.length:Int)=n
    rw [←he];exact PreH21
  have hf:=pointsf_finite_permutation l out hp ((pointf_finite_fields l).mpr ⟨PreH22,PreH23⟩)
  rcases (pointf_finite_fields out).mp hf with ⟨hfx,hfy⟩
  have hcross:=fun a b c (hm:(In a out ∧ In b out) ∧ In c out) =>
    PreH24 a b c ⟨⟨hp.mem_iff.mpr hm.1.1,hp.mem_iff.mpr hm.1.2⟩,hp.mem_iff.mpr hm.2⟩
  entailer!


theorem proof_of_quicksort_xy_points_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_partial_solve_wit_3_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_partial_solve_wit_3_pure
  right
  intro l pts n left right retval out out_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28
  have hp:pointf_permutation l out_2:=PreH16.trans PreH10
  have hlen:Zlength out_2=n := by
    have he:=hp.length_eq
    change (out_2.length:Int)=n
    rw [←he];exact PreH25
  have hf:=pointsf_finite_permutation l out_2 hp ((pointf_finite_fields l).mpr ⟨PreH26,PreH27⟩)
  rcases (pointf_finite_fields out_2).mp hf with ⟨hfx,hfy⟩
  have hcross:=fun a b c (hm:(In a out_2 ∧ In b out_2) ∧ In c out_2) =>
    PreH28 a b c ⟨⟨hp.mem_iff.mpr hm.1.1,hp.mem_iff.mpr hm.1.2⟩,hp.mem_iff.mpr hm.2⟩
  entailer!


theorem proof_of_quicksort_xy_points_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.quicksort_xy_points_partial_solve_wit_4_pure
  right
  intro l pts n left right retval out PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  have hp:pointf_permutation l out:=PreH13
  have hlen:Zlength out=n := by
    have he:=hp.length_eq
    change (out.length:Int)=n
    rw [←he];exact PreH22
  have hf:=pointsf_finite_permutation l out hp ((pointf_finite_fields l).mpr ⟨PreH23,PreH24⟩)
  rcases (pointf_finite_fields out).mp hf with ⟨hfx,hfy⟩
  have hcross:=fun a b c (hm:(In a out ∧ In b out) ∧ In c out) =>
    PreH25 a b c ⟨⟨hp.mem_iff.mpr hm.1.1,hp.mem_iff.mpr hm.1.2⟩,hp.mem_iff.mpr hm.2⟩
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_4 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_4
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_5 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_5
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_6 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_6
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_7 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_7
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_9 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_9
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_12 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_12 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_12
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_13 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_13 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_13
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_15 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_15 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_15
  right
  intro sorted pts n hull before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_lower_pop_member sorted before _ i k PreH16
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH11 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_37 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_37 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_37
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_38 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_38 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_38
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_39 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_39 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_39
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_40 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_40 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_40
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_42 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_42 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_42
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_45 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_45 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_45
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_46 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_46 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_46
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_safety_wit_48 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_48 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_safety_wit_48
  right
  intro sorted pts n hull lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hmember:sublist 0 k hull_all ⊆ sorted := pointf_upper_pop_member sorted lower before _ i k lower_n PreH19
  have ha:=hmember (pointf_Znth_mem_prefix hull_all (k-2) k d (by omega) (by omega))
  have hb:=hmember (pointf_Znth_mem_prefix hull_all (k-1) k d (by omega) (by omega))
  have hc:=pointf_Znth_mem sorted i d (by omega)
  have hx:=PreH14 _ _ _ ⟨⟨ha,hb⟩,hc⟩
  rcases hx with ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩
  have hz:fp32_isFinite (fp32_of_real (0.0:Real)) := by
    convert fp32_of_real_zero_finite using 1 <;> norm_num
  simp only [pointf_cross,pointf_get_x,pointf_get_y] at h1 h2 h3 h4 h5 h6 h7 ⊢
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_1
  right
  intro sorted hull_init n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10
  have hs:pointf_lower_scan_inv sorted (sublist 0 0 hull_init) 0 0 := by
    unfold pointf_lower_scan_inv pointf_scan_from
    rw [Zsublist_nil hull_init 0 0 (le_refl _),Zsublist_nil sorted 0 0 (le_refl _)]
    try exact .refl
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_2
  right
  intro sorted n hull_all i k PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  have hs:pointf_lower_pop_inv sorted (sublist 0 k hull_all) (sublist 0 k hull_all) i k:=⟨PreH16,Relation.ReflTransGen.refl⟩
  Exists (sublist 0 k hull_all)
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_3
  right
  intro sorted n before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  have hc:¬pointf_ccw (Znth (k-2) hull_all default_pointf) (Znth (k-1) hull_all default_pointf) (Znth i sorted default_pointf) := by
    unfold pointf_ccw
    rw [←Znth_indep hull_all (k-2) d default_pointf (by omega),←Znth_indep hull_all (k-1) d default_pointf (by omega),←Znth_indep sorted i d default_pointf (by omega)]
    apply fp32_le_not_gt
    simpa only [pointf_cross,pointf_get_x,pointf_get_y,pointf_real_literal_zero] using PreH1
  have hs:=pointf_lower_pop_drop sorted before hull_all i k (by omega) PreH17 hc
  Exists before
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_4_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_4_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_4_1
  right
  intro sorted n before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
  have hk:0≤k ∧ k<Zlength hull_all := by omega
  have hi:0≤i ∧ i<Zlength sorted := by omega
  have hlen:Zlength (sublist 0 k hull_all)=k := by rw [pointf_sublist_length hull_all 0 k (by omega) (by omega),Int.sub_zero]
  have hs:pointf_pop_stopped (Znth i sorted default_pointf) (sublist 0 k hull_all) := by
    left;rw [hlen];exact PreH1
  have hinv:=pointf_lower_scan_append sorted before (sublist 0 k hull_all) i k hi PreH16 hs
  have hf:=pointsf_finite_replace hull_all k (Znth i sorted default_pointf)
    ((pointf_finite_fields hull_all).mpr ⟨PreH14,PreH15⟩)
    (pointsf_finite_Znth sorted i ((pointf_finite_fields sorted).mpr ⟨PreH9,PreH10⟩) hi)
  rcases (pointf_finite_fields _).mp hf with ⟨hfx,hfy⟩
  rw [pointf_store_pair hull_all k (Znth i sorted d) d hk,Znth_indep sorted i d default_pointf hi]
  rw [pointf_prefix_store_snoc hull_all k (Znth i sorted default_pointf) hk]
  simp only [Zlength_replace_Znth]
  have hdone:n≤i+1 → 2≤k+1 := by
    intro hdone
    have hp:=pointf_lower_pop_positive sorted before (sublist 0 k hull_all) i k (by omega) (by omega) PreH16
    rw [hlen] at hp
    omega
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_4_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_4_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_4_2
  right
  intro sorted n before hull_all i k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  have hk:0≤k ∧ k<Zlength hull_all := by omega
  have hi:0≤i ∧ i<Zlength sorted := by omega
  have hlen:Zlength (sublist 0 k hull_all)=k := by rw [pointf_sublist_length hull_all 0 k (by omega) (by omega),Int.sub_zero]
  have hs:pointf_pop_stopped (Znth i sorted default_pointf) (sublist 0 k hull_all) := by
    right
    refine ⟨by rw [hlen];omega,?_⟩
    unfold pointf_ccw
    rw [pointf_cross_prefix sorted hull_all i k d hi (by omega)]
    simpa only [pointf_cross,pointf_get_x,pointf_get_y,pointf_real_literal_zero] using PreH1
  have hinv:=pointf_lower_scan_append sorted before (sublist 0 k hull_all) i k hi PreH17 hs
  have hf:=pointsf_finite_replace hull_all k (Znth i sorted default_pointf)
    ((pointf_finite_fields hull_all).mpr ⟨PreH15,PreH16⟩)
    (pointsf_finite_Znth sorted i ((pointf_finite_fields sorted).mpr ⟨PreH10,PreH11⟩) hi)
  rcases (pointf_finite_fields _).mp hf with ⟨hfx,hfy⟩
  rw [pointf_store_pair hull_all k (Znth i sorted d) d hk,Znth_indep sorted i d default_pointf hi]
  rw [pointf_prefix_store_snoc hull_all k (Znth i sorted default_pointf) hk]
  simp only [Zlength_replace_Znth]
  have hdone:n≤i+1 → 2≤k+1 := by
    intro hdone
    have hp:=pointf_lower_pop_positive sorted before (sublist 0 k hull_all) i k (by omega) (by omega) PreH17
    rw [hlen] at hp
    omega
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_5
  right
  intro sorted n hull_all i k PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  have hi:i=n := by omega
  have hlen:Zlength (sublist 0 k hull_all)=k := by rw [pointf_sublist_length hull_all 0 k (by omega) (by omega),Int.sub_zero]
  have hscan:pointf_scan_from [] sorted (sublist 0 k hull_all) := by
    simpa only [pointf_lower_scan_inv,hi,sublist_self sorted n PreH8.symm] using PreH16
  have hs:pointf_upper_scan_inv sorted (sublist 0 k hull_all) (sublist 0 k hull_all) (n-1) k k := by
    refine ⟨(sublist_self _ k hlen.symm).symm,hscan,?_⟩
    unfold pointf_upper_scan_from
    rw [PreH8,Zsublist_nil sorted (n-1) (n-1) (le_refl _),List.reverse_nil]
    try exact .refl
  rw [pointf_prefix_prefix hull_all k k (by omega) (le_refl _)]
  have he:(n-2)+1=n-1 := by omega
  rw [he]
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_6
  right
  intro sorted n lower hull_all i lower_n k PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  have hlen:Zlength (sublist 0 k hull_all)=k := by rw [pointf_sublist_length hull_all 0 k (by omega) (by omega),Int.sub_zero]
  have hlower:Zlength (sublist 0 lower_n (sublist 0 k hull_all))=lower_n := by rw [pointf_sublist_length _ 0 lower_n (by omega) (by omega),Int.sub_zero]
  have hs:pointf_upper_pop_inv sorted lower (sublist 0 k hull_all) (sublist 0 k hull_all) i k lower_n := ⟨PreH19,Relation.ReflTransGen.refl,PreH10⟩
  rw [hlower,←PreH10,PreH11]
  Exists (sublist 0 k hull_all)
  rw [hlen]
  have hk:=PreH22 (by omega)
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_7
  right
  intro sorted n lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  have hlen:Zlength (sublist 0 k hull_all)=k := by rw [pointf_sublist_length hull_all 0 k (by omega) (by omega),Int.sub_zero]
  have hlower:Zlength (sublist 0 lower_n (sublist 0 k hull_all))=lower_n := by rw [pointf_sublist_length _ 0 lower_n (by omega) (by omega),Int.sub_zero]
  have hc:¬pointf_ccw (Znth (k-2) hull_all default_pointf) (Znth (k-1) hull_all default_pointf) (Znth i sorted default_pointf) := by
    unfold pointf_ccw
    rw [←Znth_indep hull_all (k-2) d default_pointf (by omega),←Znth_indep hull_all (k-1) d default_pointf (by omega),←Znth_indep sorted i d default_pointf (by omega)]
    apply fp32_le_not_gt
    simpa only [pointf_cross,pointf_get_x,pointf_get_y,pointf_real_literal_zero] using PreH1
  have hs:=pointf_upper_pop_drop sorted lower before hull_all i k lower_n (by omega) (by omega) PreH20 hc
  have he:sublist 0 lower_n (sublist 0 (k-1) hull_all)=lower := by
    rw [pointf_prefix_prefix hull_all lower_n (k-1) (by omega) (by omega)]
    rw [pointf_prefix_prefix hull_all lower_n k (by omega) (by omega)] at PreH11
    exact PreH11.symm
  rw [hlower,he,←PreH10,PreH12]
  Exists before
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_8_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_8_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_8_1
  right
  intro sorted n lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24
  have hk:0≤k ∧ k<Zlength hull_all := by omega
  have hi:0≤i ∧ i<Zlength sorted := by omega
  have hlen:Zlength (sublist 0 k hull_all)=k := by rw [pointf_sublist_length hull_all 0 k (by omega) (by omega),Int.sub_zero]
  have hstop:pointf_upper_pop_stopped lower_n (Znth i sorted default_pointf) (sublist 0 k hull_all) := by
    left;rw [hlen];exact PreH1
  have hinv:=pointf_upper_scan_append sorted lower before (sublist 0 k hull_all) i k lower_n (by omega) (by omega) PreH19 hstop
  have htrace:=pointf_upper_trace_length lower_n (Znth i sorted default_pointf) before (sublist 0 k hull_all) PreH19.2.1
  rw [hlen] at htrace
  have hf:=pointsf_finite_replace hull_all k (Znth i sorted default_pointf)
    ((pointf_finite_fields hull_all).mpr ⟨PreH17,PreH18⟩)
    (pointsf_finite_Znth sorted i ((pointf_finite_fields sorted).mpr ⟨PreH12,PreH13⟩) hi)
  rcases (pointf_finite_fields _).mp hf with ⟨hfx,hfy⟩
  rw [pointf_store_pair hull_all k (Znth i sorted d) d hk,Znth_indep sorted i d default_pointf hi]
  rw [pointf_prefix_store_snoc hull_all k (Znth i sorted default_pointf) hk]
  have hprefix:sublist 0 lower_n ((sublist 0 k hull_all)++[Znth i sorted default_pointf])=lower := by
    rw [pointf_prefix_append (sublist 0 k hull_all) _ lower_n (by omega)]
    exact PreH10.symm
  rw [hprefix]
  have he:(i-1)+1=i := by omega
  rw [he]
  simp only [Zlength_replace_Znth]
  have hcap: k+1≤lower_n+(n-i) := by omega
  have hstrict:1≤i → k+1<2*n := by omega
  entailer!


theorem proof_of_andrew_build_from_sorted_entail_wit_8_2 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_8_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_entail_wit_8_2
  right
  intro sorted n lower before hull_all i lower_n k d PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
  have hk:0≤k ∧ k<Zlength hull_all := by omega
  have hi:0≤i ∧ i<Zlength sorted := by omega
  have hlen:Zlength (sublist 0 k hull_all)=k := by rw [pointf_sublist_length hull_all 0 k (by omega) (by omega),Int.sub_zero]
  have hstop:pointf_upper_pop_stopped lower_n (Znth i sorted default_pointf) (sublist 0 k hull_all) := by
    right;right
    refine ⟨by rw [hlen];omega,by rw [hlen];omega,?_⟩
    unfold pointf_ccw
    rw [pointf_cross_prefix sorted hull_all i k d hi (by omega)]
    simpa only [pointf_cross,pointf_get_x,pointf_get_y,pointf_real_literal_zero] using PreH1
  have hinv:=pointf_upper_scan_append sorted lower before (sublist 0 k hull_all) i k lower_n (by omega) (by omega) PreH20 hstop
  have htrace:=pointf_upper_trace_length lower_n (Znth i sorted default_pointf) before (sublist 0 k hull_all) PreH20.2.1
  rw [hlen] at htrace
  have hf:=pointsf_finite_replace hull_all k (Znth i sorted default_pointf)
    ((pointf_finite_fields hull_all).mpr ⟨PreH18,PreH19⟩)
    (pointsf_finite_Znth sorted i ((pointf_finite_fields sorted).mpr ⟨PreH13,PreH14⟩) hi)
  rcases (pointf_finite_fields _).mp hf with ⟨hfx,hfy⟩
  rw [pointf_store_pair hull_all k (Znth i sorted d) d hk,Znth_indep sorted i d default_pointf hi]
  rw [pointf_prefix_store_snoc hull_all k (Znth i sorted default_pointf) hk]
  have hprefix:sublist 0 lower_n ((sublist 0 k hull_all)++[Znth i sorted default_pointf])=lower := by
    rw [pointf_prefix_append (sublist 0 k hull_all) _ lower_n (by omega)]
    exact PreH11.symm
  rw [hprefix]
  have he:(i-1)+1=i := by omega
  rw [he]
  simp only [Zlength_replace_Znth]
  have hcap: k+1≤lower_n+(n-i) := by omega
  have hstrict:1≤i → k+1<2*n := by omega
  entailer!


theorem proof_of_andrew_build_from_sorted_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.andrew_build_from_sorted_return_wit_1
  right
  intro sorted n lower hull_all i lower_n k PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
  have hi:i+1=0 := by omega
  have hs:is_andrew_hull_float sorted sorted (sublist 0 (k-1) hull_all) := by
    refine ⟨List.Perm.refl _,PreH15,?_⟩
    rw [if_neg (by omega)]
    refine ⟨lower,sublist 0 k hull_all,PreH19.2.1,?_,?_⟩
    · rw [←PreH9]
      simpa only [hi] using PreH19.2.2
    · exact (pointf_prefix_dropLast hull_all k (by omega)).symm
  have hlen:Zlength (sublist 0 (k-1) hull_all)=k-1 := by rw [pointf_sublist_length hull_all 0 (k-1) (by omega) (by omega),Int.sub_zero]
  entailer!


theorem proof_of_convex_hull_float_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.convex_hull_float_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.convex_hull_float_return_wit_1
  right
  intro input hull_init n out retval pts_out hull_all out_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
  have hs:is_andrew_hull_float input pts_out out_2:=⟨PreH4.trans PreH3.1,PreH3.2⟩
  entailer!


theorem proof_of_convex_hull_float_partial_solve_wit_2_pure : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.convex_hull_float_partial_solve_wit_2_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_goal.convex_hull_float_partial_solve_wit_2_pure
  right
  intro input hull_init pts n hull out PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  have hp:pointf_permutation input out:=PreH3
  have hlen:Zlength out=n := by
    have he:=hp.length_eq
    change (out.length:Int)=n
    rw [←he];exact PreH8
  have hf:=pointsf_finite_permutation input out hp ((pointf_finite_fields input).mpr ⟨PreH9,PreH10⟩)
  rcases (pointf_finite_fields out).mp hf with ⟨hfx,hfy⟩
  have hcross:=fun a b c (hm:(In a out ∧ In b out) ∧ In c out) =>
    PreH11 a b c ⟨⟨hp.mem_iff.mpr hm.1.1,hp.mem_iff.mpr hm.1.2⟩,hp.mem_iff.mpr hm.2⟩
  have hs:pointf_xy_sorted out := by simpa only [pointf_xy_sorted,hlen] using PreH5
  entailer!



end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_proof_manual
