import SimpleC.EE.QCP_demos_human.sll_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.sll_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib



theorem proof_of_length_safety_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.length_safety_wit_2_split_goal_1 := by
  intro l p l1 l2 n p_2 l3 p_data p_next PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  have hn := Zlength_nonneg l3
  rw [PreH2, PreH1, Zlength_app, Zlength_cons] at PreH4
  change n + 1 <= INT_MAX
  omega

theorem proof_of_length_safety_wit_2_split_goal_2 : SimpleC.EE.QCP_demos_human.sll_goal.length_safety_wit_2_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hn := Zlength_nonneg l1
  entailer_with (omega)

theorem proof_of_length_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.length_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_length_entail_wit_1_split_goal_2 : SimpleC.EE.QCP_demos_human.sll_goal.length_entail_wit_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_length_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.length_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero p_2 l2 (by assumption))
  pureIntros
  subst l2 l
  simp only [List.append_nil]
  entailer!

theorem proof_of_length_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.length_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l
  exact sllseg_sll p p_2 l1 l2

theorem proof_of_reverse_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_reverse_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.reverse_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_reverse_alter_style1_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_reverse_alter_style2_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v_inv l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v_inv l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_entail_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem proof_of_reverse_alter_style3_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.append_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_long_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero xn l1b (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.append_long_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero xn l1b (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_return_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_long_return_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_return_wit_3_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.append_long_return_wit_3_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_2p_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_human.sll_goal.append_2p_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero pt_v l1b PreH2)
  pureIntros
  subst l1b
  simp only [List.append_nil] at PreH1
  subst l1
  exact sllseg_sll pres_v y l1a l2

theorem proof_of_length_safety_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.length_safety_wit_2 := by
  right
  intro l p l2 p_2 l3 p_data p_next l1 n PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  repeat' first
    | exact proof_of_length_safety_wit_2_split_goal_2 l p l2 p_2 l3 p_data p_next l1 n PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_length_safety_wit_2_split_goal_2 l p l2 p_2 l3 p_data p_next l1 n PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_length_safety_wit_2_split_goal_2 l p l2 p_2 l3 p_data p_next l1 n PreH1 PreH2 PreH3 PreH4 PreH5
    | exact proof_of_length_safety_wit_2_split_goal_1 l p l2 p_2 l3 p_data p_next l1 n PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_length_safety_wit_2_split_goal_1 l p l2 p_2 l3 p_data p_next l1 n PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_length_safety_wit_2_split_goal_1 l p l2 p_2 l3 p_data p_next l1 n PreH1 PreH2 PreH3 PreH4 PreH5
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_length_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.length_entail_wit_1 := by
  right
  intro l PreH1 state hs
  repeat' first
    | exact proof_of_length_entail_wit_1_split_goal_1 l PreH1 state hs
    | exact (proof_of_length_entail_wit_1_split_goal_1 l PreH1 state hs).2
    | exact proof_of_length_entail_wit_1_split_goal_1 l PreH1
    | exact proof_of_length_entail_wit_1_split_goal_2 l PreH1 state hs
    | exact (proof_of_length_entail_wit_1_split_goal_2 l PreH1 state hs).2
    | exact proof_of_length_entail_wit_1_split_goal_2 l PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_length_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.length_return_wit_1 := by
  aggressive_pre_process
  all_goals first
    | Goal_apply proof_of_length_return_wit_1_split_goal_spatial
    | Goal_apply proof_of_length_return_wit_1_split_goal_1

theorem proof_of_reverse_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_entail_wit_1 := by
  right
  intro l state hs
  repeat' first
    | exact proof_of_reverse_entail_wit_1_split_goal_1 l state hs
    | exact (proof_of_reverse_entail_wit_1_split_goal_1 l state hs).2
    | exact proof_of_reverse_entail_wit_1_split_goal_1 l
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_return_wit_1 := by
  right
  intro l l1 l2 v PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2 state hs
    | exact (proof_of_reverse_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2 state hs).2
    | exact proof_of_reverse_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2
    | exact proof_of_reverse_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2 state hs
    | exact (proof_of_reverse_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2 state hs).2
    | exact proof_of_reverse_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style1_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_entail_wit_1 := by
  right
  intro l state hs
  repeat' first
    | exact proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 l state hs
    | exact (proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 l state hs).2
    | exact proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 l
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style1_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_return_wit_1 := by
  right
  intro l l1 l2 v PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style1_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_1 l l1 l2 v PreH1 PreH2
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial l l1 l2 v PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style2_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_entail_wit_1 := by
  right
  intro l state hs
  repeat' first
    | exact proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 l state hs
    | exact (proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 l state hs).2
    | exact proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 l
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style2_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_return_wit_1 := by
  right
  intro l l1 l2 v_inv PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_alter_style2_return_wit_1_split_goal_1 l l1 l2 v_inv PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style2_return_wit_1_split_goal_1 l l1 l2 v_inv PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style2_return_wit_1_split_goal_1 l l1 l2 v_inv PreH1 PreH2
    | exact proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial l l1 l2 v_inv PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial l l1 l2 v_inv PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial l l1 l2 v_inv PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem manual_reverse_alter_style3_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_entail_wit_2 := by
  pre_process
  all_goals entailer!

theorem proof_of_reverse_alter_style3_entail_wit_4 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_entail_wit_4 := by
  right
  intro l v l2 l2_new v_data l1 PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 l v l2 l2_new v_data l1 PreH1 PreH2 PreH3 state hs
    | exact (proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 l v l2 l2_new v_data l1 PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 l v l2 l2_new v_data l1 PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style3_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_return_wit_1 := by
  right
  intro l v l1 l2 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style3_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.append_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst t_next
  sep_apply (sllseg_len1 t t_data u PreH4)
  sep_apply (sllseg_sllseg x_2 t u l1a [t_data])
  Exists (l1a ++ [t_data]) l1b_new u_data u_next
  entailer!
  rw [← PreH3, PreH1]
  simp only [List.append_assoc, List.singleton_append]

theorem proof_of_append_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_return_wit_1 := by
  left
  pre_process
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero u l1b (by assumption))
  pureIntros
  subst l1b
  rw [← PreH2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  sep_apply_r_atomic (sllseg_sll x_2 t l1a (t_data :: l2))
  cancel (sllseg x_2 t l1a)
  rw [sll.eq_2]
  Exists y
  entailer!

theorem proof_of_append_return_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.append_return_wit_2 := by
  right
  intro l1 l2 x PreH1 state hs
  repeat' first
    | exact proof_of_append_return_wit_2_split_goal_spatial l1 x PreH1 state hs
    | exact (proof_of_append_return_wit_2_split_goal_spatial l1 x PreH1 state hs).2
    | exact proof_of_append_return_wit_2_split_goal_spatial l1 x PreH1
    | exact proof_of_append_return_wit_2_split_goal_1 l1 l2 x PreH1 state hs
    | exact (proof_of_append_return_wit_2_split_goal_1 l1 l2 x PreH1 state hs).2
    | exact proof_of_append_return_wit_2_split_goal_1 l1 l2 x PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_long_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.append_long_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst t_next
  sep_apply (sllseg_len1 t b u PreH5)
  sep_apply (sllseg_sllseg x_2 t u l1a [b])
  Exists (l1a ++ [b]) c l1d un
  entailer!
  rw [← PreH3, PreH1]
  simp only [List.append_assoc, List.singleton_append]

theorem proof_of_append_long_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_long_return_wit_1 := by
  left
  pre_process
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero u l1c (by assumption))
  pureIntros
  subst l1c
  rw [← PreH2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  sep_apply_r_atomic (sllseg_sll x_2 t l1a (b :: l2))
  cancel (sllseg x_2 t l1a)
  rw [sll.eq_2]
  Exists y
  entailer!

theorem proof_of_append_long_return_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.append_long_return_wit_2 := by
  right
  intro l1 l2 x a l1b xn PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_append_long_return_wit_2_split_goal_spatial l1 x a l1b xn PreH1 PreH2 PreH3 state hs
    | exact (proof_of_append_long_return_wit_2_split_goal_spatial l1 x a l1b xn PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_append_long_return_wit_2_split_goal_spatial l1 x a l1b xn PreH1 PreH2 PreH3
    | exact proof_of_append_long_return_wit_2_split_goal_1 l1 l2 x a l1b xn PreH1 PreH2 PreH3 state hs
    | exact (proof_of_append_long_return_wit_2_split_goal_1 l1 l2 x a l1b xn PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_append_long_return_wit_2_split_goal_1 l1 l2 x a l1b xn PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_long_return_wit_3 : SimpleC.EE.QCP_demos_human.sll_goal.append_long_return_wit_3 := by
  right
  intro l1 l2 x PreH1 state hs
  repeat' first
    | exact proof_of_append_long_return_wit_3_split_goal_1 l1 l2 x PreH1 state hs
    | exact (proof_of_append_long_return_wit_3_split_goal_1 l1 l2 x PreH1 state hs).2
    | exact proof_of_append_long_return_wit_3_split_goal_1 l1 l2 x PreH1
    | exact proof_of_append_long_return_wit_3_split_goal_spatial l1 x PreH1 state hs
    | exact (proof_of_append_long_return_wit_3_split_goal_spatial l1 x PreH1 state hs).2
    | exact proof_of_append_long_return_wit_3_split_goal_spatial l1 x PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_2p_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_2p_entail_wit_1 := by
  left
  pre_process
  Exists ([] : List Int) l1
  simp only [sllbseg, List.nil_append]
  entailer!

theorem proof_of_append_2p_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.append_2p_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_not_zero pt_v l1b PreH2)
  Intros q a xs
  sep_apply (sllbseg_len1 pt pt_v a PreH2)
  sep_apply (sllbseg_sllbseg &("x") pt (next_addr pt_v) l1a [a])
  Exists (l1a ++ [a]) xs q
  entailer!
  all_goals subst_vars; simp_all only [List.append_assoc, List.cons_append, List.nil_append]

theorem proof_of_append_2p_return_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_2p_return_wit_1 := by
  right
  intro l1 l2 l1a y pres_v l1b pt_v PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_append_2p_return_wit_1_split_goal_spatial l1 l2 l1a y pres_v l1b pt_v PreH1 PreH2 state hs
    | exact (proof_of_append_2p_return_wit_1_split_goal_spatial l1 l2 l1a y pres_v l1b pt_v PreH1 PreH2 state hs).2
    | exact proof_of_append_2p_return_wit_1_split_goal_spatial l1 l2 l1a y pres_v l1b pt_v PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_length_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.length_entail_wit_2 := by
  left
  pre_process
  letI : CEnv := sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllseg_len1 p_2 p_data p_next PreH5)
  sep_apply (sllseg_sllseg p p_2 p_next l1 [p_data])
  Exists (l1 ++ [p_data]) l3
  entailer!
  all_goals first
    | (rw [Zlength_app, Zlength_cons, Zlength_nil, PreH3]; omega)
    | (rw [PreH2, PreH1]; simp only [List.append_assoc, List.singleton_append])

theorem proof_of_reverse_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_entail_wit_2 := by
  pre_process
  Exists (v_data :: l1) l2_new
  entailer!
  all_goals first
    | (simp only [sll]
       Exists w
       entailer!)
    | (rw [PreH2, PreH1]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append])

theorem proof_of_reverse_alter_style1_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_entail_wit_2 := by
  pre_process
  Exists (x :: l1) xs
  entailer!
  all_goals first
    | (simp only [sll]
       Exists w
       entailer!)
    | (rw [PreH2, PreH1]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append])

theorem proof_of_reverse_alter_style2_entail_wit_2 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_entail_wit_2 := by
  pre_process
  Exists (x :: l1) xs
  entailer!
  all_goals first
    | (simp only [sll]
       Exists w_inv
       entailer!)
    | (rw [PreH2, PreH1]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append])

theorem proof_of_reverse_alter_style3_entail_wit_3 : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_entail_wit_3 := by
  pre_process
  Exists ([] : List Int) l
  entailer!

theorem proof_of_append_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_entail_wit_1 := by
  pre_process
  Exists ([] : List Int) l1n x_data x_next
  entailer!
  simp only [sllseg]
  entailer!

theorem proof_of_append_long_entail_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_long_entail_wit_1 := by
  pre_process
  Exists ([] : List Int) a l1b xn
  entailer!
  simp only [sllseg]
  entailer!

theorem proof_of_append_2p_which_implies_wit_1 : SimpleC.EE.QCP_demos_human.sll_goal.append_2p_which_implies_wit_1 := by
  pre_process
  sep_apply sllbseg_2_sllseg
  Intros y'
  Exists y'
  subst pt_v
  entailer!

end SimpleC.EE.QCP_demos_human.sll_proof_manual
