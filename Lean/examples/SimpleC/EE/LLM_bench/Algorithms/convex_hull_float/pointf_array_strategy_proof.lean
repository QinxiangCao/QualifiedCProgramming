import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance pointf_arrayStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance (va : String → addr) (vt : String → c_object_type) :
    @PointFSize (pointf_array_c_program.ProgramCEnv va vt) ⟨SimpleC.SL.CArch.Arch32⟩ :=
  @PointFSize.mk (pointf_array_c_program.ProgramCEnv va vt) ⟨SimpleC.SL.CArch.Arch32⟩
    (pointf_array_c_program.sizeof_struct_PointF_1 va vt)


theorem pointf_array_strategy20_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy20 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy20
  simp only [store_pointf, pointf_mk, pointf_get_x, pointf_get_y]
  pre_process_default
  pureIntros
  subst_vars
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  Intros_r vx vy
  wand_elim
  pre_process_default
  entailer!

theorem pointf_array_strategy25_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy25 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy25
  pre_process_default
  pureIntros
  subst_vars
  simp only [pointf_mk, pointf_get_x, pointf_get_y]
  sep_apply (pointf_missing_i_merge_to_full p i n (Znth i l __default_PointF) l (by omega))
  simp only [replace_Znth_Znth]
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy26_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy26 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy26
  pre_process_default
  pureIntros
  subst_vars
  simp only [pointf_mk, pointf_get_x, pointf_get_y]
  sep_apply (pointf_missing_i_merge_to_seg p x i y (Znth (i-x) l __default_PointF) l (by omega))
  simp only [replace_Znth_Znth]
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy34_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy34 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy34
  simp only [store_pointf, pointf_mk, pointf_get_x, pointf_get_y]
  pre_process_default

theorem pointf_array_strategy35_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy35 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy35
  simp only [store_pointf, pointf_mk, pointf_get_x, pointf_get_y]
  pre_process_default

theorem pointf_array_strategy19_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy19 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy19
  simp only [store_pointf, pointf_mk, pointf_get_x, pointf_get_y]
  pre_process_default

theorem pointf_array_strategy1_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy1 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy1
  pre_process_default
  pureIntros
  subst_vars
  prop_apply (PointFArray.full_Zlength p n l)
  pureIntros
  sep_apply (pointf_full_split_to_missing_i p i n l default_pointf (by omega))
  cancel
  Intros_r v d
  wand_elim
  pureIntros
  subst_vars
  rw [Znth_indep l i default_pointf d (by omega)] at *
  unfold store_pointf
  pre_process_default
  all_goals entailer!

theorem pointf_array_strategy4_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy4
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy5_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy5
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy6_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy6
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy7_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy7 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy7
  pre_process_default
  pureIntros
  subst_vars
  prop_apply (PointFArray.seg_Zlength p x y l)
  pureIntros
  sep_apply (pointf_seg_split_to_missing_i p x i y l default_pointf (by omega))
  cancel
  Intros_r v d
  wand_elim
  pureIntros
  subst_vars
  rw [Znth_indep l (i-x) default_pointf d (by omega)] at *
  unfold store_pointf
  pre_process_default
  all_goals entailer!

theorem pointf_array_strategy8_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy8 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy8
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (PointFArray.seg_merge_to_seg p x y z l1 l2 (by omega))
  exact fun _ h => h

theorem pointf_array_strategy9_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy9 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy9
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!)
  rename_i l1 l2 hlen
  prop_apply (PointFArray.seg_Zlength p x z (l1 ++ l2))
  pureIntros
  sep_apply (PointFArray.seg_split_to_seg p x y z (l1 ++ l2) (by omega))
  have hleft : sublist 0 (y-x) (l1 ++ l2) = l1 := by rw [← hlen, sublist_app_exact1]
  have hright : sublist (y-x) (z-x) (l1 ++ l2) = l2 := by
    rw [sublist_split_app_r (y-x) (z-x) (y-x) l1 l2 hlen (by omega)]
    simp only [Int.sub_self]
    apply sublist_self
    simp only [Zlength_app] at *
    omega
  rw [hleft, hright]
  exact fun _ h => h

theorem pointf_array_strategy10_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy10 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy10
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!)

theorem pointf_array_strategy13_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy13 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy13
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (PointFArray.undef_full_split_to_undef_missing_i p 0 n (by omega))
  sep_apply (PointFArray.undef_missing_i_to_undef_seg_head p 0 n (by omega))
  change (PointFArray.undef_seg p (0+1) n ** undef_pointf (p+0*sizeof(struct "PointF"))) |-- _
  simp only [Int.zero_mul, Int.add_zero, Int.zero_add]
  unfold undef_pointf
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  all_goals (try cancel; try wand_elim; pre_process_default; try entailer!)

theorem pointf_array_strategy15_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy15 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy15
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (PointFArray.undef_seg_split_to_undef_missing_i p x x y (by omega))
  sep_apply (PointFArray.undef_missing_i_to_undef_seg_head p x y (by omega))
  change (PointFArray.undef_seg p (x+1) y ** undef_pointf (p+x*sizeof(struct "PointF"))) |-- _
  unfold undef_pointf
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy29_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy29 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy29
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy28_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy28 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy28
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy2_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy2 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy2
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_missing_i_merge_to_full p i n (Znth i l __default_PointF) l (by omega))
  simp only [replace_Znth_Znth]
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy11_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy11 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy11
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_missing_i_merge_to_seg p x i y (Znth (i-x) l __default_PointF) l (by omega))
  simp only [replace_Znth_Znth]
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy17_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy17 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy17
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_array_store_undef_tail_to_undef_seg p x z a (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy18_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy18 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy18
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_array_seg_snoc_store p x y l a (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy14_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy14 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy14
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (PointFArray.undef_full_split_to_undef_missing_i p 0 n (by omega))
  sep_apply (PointFArray.undef_missing_i_to_undef_seg_head p 0 n (by omega))
  change (PointFArray.undef_seg p (0+1) n ** undef_pointf (p+0*sizeof(struct "PointF"))) |-- _
  simp only [Int.zero_mul, Int.add_zero, Int.zero_add]
  unfold undef_pointf
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  all_goals (try cancel; try wand_elim; pre_process_default; try entailer!)

theorem pointf_array_strategy16_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy16 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy16
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (PointFArray.undef_seg_split_to_undef_missing_i p x x y (by omega))
  sep_apply (PointFArray.undef_missing_i_to_undef_seg_head p x y (by omega))
  change (PointFArray.undef_seg p (x+1) y ** undef_pointf (p+x*sizeof(struct "PointF"))) |-- _
  unfold undef_pointf
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  all_goals (try cancel; try wand_elim; pre_process_default; try entailer!)

theorem pointf_array_strategy30_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy30 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy30
  simp only [store_pointf, pointf_mk, pointf_get_x, pointf_get_y]
  pre_process_default
  pureIntros
  subst_vars
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  Intros_r value
  wand_elim
  pre_process_default
  all_goals (subst_vars; entailer!)

theorem pointf_array_strategy31_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy31 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy31
  simp only [store_pointf, pointf_mk, pointf_get_x, pointf_get_y]
  pre_process_default
  pureIntros
  subst_vars
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  Intros_r value
  wand_elim
  pre_process_default
  all_goals (subst_vars; entailer!)

theorem pointf_array_strategy21_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy21 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy21
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_full_split_to_missing_i p i n l __default_PointF (by omega))
  unfold store_pointf pointf_get_x pointf_get_y
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  Intros_r value
  wand_elim
  pre_process_default
  all_goals (subst_vars; entailer!)

theorem pointf_array_strategy22_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy22 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy22
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_full_split_to_missing_i p i n l __default_PointF (by omega))
  unfold store_pointf pointf_get_x pointf_get_y
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  Intros_r value
  wand_elim
  pre_process_default
  all_goals (subst_vars; entailer!)

theorem pointf_array_strategy23_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy23 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy23
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_seg_split_to_missing_i p x i y l __default_PointF (by omega))
  unfold store_pointf pointf_get_x pointf_get_y
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  Intros_r value
  wand_elim
  pre_process_default
  all_goals (subst_vars; entailer!)

theorem pointf_array_strategy24_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy24 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy24
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_seg_split_to_missing_i p x i y l __default_PointF (by omega))
  unfold store_pointf pointf_get_x pointf_get_y
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)
  Intros_r value
  wand_elim
  pre_process_default
  all_goals (subst_vars; entailer!)

theorem pointf_array_strategy3_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy3 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy3
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_missing_i_merge_to_full p i n v l (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

theorem pointf_array_strategy12_correctness : SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy12 := by
  letI : CEnv := pointf_array_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  unfold SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_goal.pointf_array_strategy12
  pre_process_default
  pureIntros
  subst_vars
  sep_apply (pointf_missing_i_merge_to_seg p x i y v l (by omega))
  all_goals (try cancel; try wand_elim; pureIntros; subst_vars; try cancel; try entailer!; try exact fun _ h => h)

end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.pointf_array_strategy_proof
