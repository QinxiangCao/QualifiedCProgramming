import SimpleC.EE.QCP_demos_LLM.generated.sll_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.sll_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib


theorem proof_of_length_safety_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_safety_wit_2_split_goal_1 := by
  intro l p l1 l2 l3 pnext pdata n p_2 PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  have hn := Zlength_nonneg l3
  rw [PreH1, PreH4, Zlength_app, Zlength_cons] at PreH5
  change n + 1 <= INT_MAX
  omega

theorem proof_of_length_safety_wit_2_split_goal_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_safety_wit_2_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hn := Zlength_nonneg l1
  entailer_with (omega)

theorem proof_of_length_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_length_entail_wit_1_split_goal_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_entail_wit_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_length_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero p_2 l2 (by assumption))
  pureIntros
  subst l2 l
  simp only [List.append_nil]
  entailer!

theorem proof_of_length_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l
  exact sllseg_sll p p_2 l1 l2

theorem proof_of_reverse_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_reverse_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem proof_of_reverse_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_reverse_alter_style1_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem proof_of_reverse_alter_style1_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_entail_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_reverse_alter_style2_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem proof_of_reverse_alter_style2_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v_inv l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v_inv l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style3_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_entail_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  subst_vars
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem proof_of_reverse_alter_style3_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero v l2 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_append_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals rfl

theorem proof_of_append_long_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero xn l1b (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero xn l1b (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_return_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_return_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_long_return_wit_3_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_return_wit_3_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero x l1 (by assumption))
  pureIntros
  subst_vars
  try simp only [List.append_nil, List.nil_append, List.reverse_reverse]
  entailer!

theorem proof_of_append_2p_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_2p_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  exact sllseg_sll presv y l1 l2

theorem proof_of_length_safety_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_safety_wit_2 := by
  right
  intro l p p_2 n l1 l2 l3 pnext pdata PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  repeat' first
    | exact proof_of_length_safety_wit_2_split_goal_1 l p p_2 n l1 l2 l3 pnext pdata PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_length_safety_wit_2_split_goal_1 l p p_2 n l1 l2 l3 pnext pdata PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_length_safety_wit_2_split_goal_1 l p p_2 n l1 l2 l3 pnext pdata PreH1 PreH2 PreH3 PreH4 PreH5
    | exact proof_of_length_safety_wit_2_split_goal_2 l p p_2 n l1 l2 l3 pnext pdata PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_length_safety_wit_2_split_goal_2 l p p_2 n l1 l2 l3 pnext pdata PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_length_safety_wit_2_split_goal_2 l p p_2 n l1 l2 l3 pnext pdata PreH1 PreH2 PreH3 PreH4 PreH5
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_length_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_entail_wit_1 := by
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

theorem proof_of_length_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_entail_wit_3 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sllseg_len1 p_2 pdata pnext (by assumption))
  sep_apply (sllseg_sllseg p p_2 pnext l1 [pdata])
  Exists (l1 ++ [pdata]) l3
  entailer!
  all_goals first
    | subst_vars; simp_all only [List.append_assoc, List.cons_append, List.nil_append]
    | simp only [Zlength_app, Zlength_cons, Zlength_nil]; omega

theorem proof_of_length_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_return_wit_1 := by
  right
  intro l p p_2 n l1 l2 PreH1 PreH2 PreH3 PreH4 state hs
  repeat' first
    | exact proof_of_length_return_wit_1_split_goal_1 l p p_2 n l1 l2 PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_length_return_wit_1_split_goal_1 l p p_2 n l1 l2 PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_length_return_wit_1_split_goal_1 l p p_2 n l1 l2 PreH1 PreH2 PreH3 PreH4
    | exact proof_of_length_return_wit_1_split_goal_spatial l p p_2 n l1 l2 PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_length_return_wit_1_split_goal_spatial l p p_2 n l1 l2 PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_length_return_wit_1_split_goal_spatial l p p_2 n l1 l2 PreH1 PreH2 PreH3 PreH4
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_entail_wit_1 := by
  right
  intro l state hs
  repeat' first
    | exact proof_of_reverse_entail_wit_1_split_goal_1 l state hs
    | exact (proof_of_reverse_entail_wit_1_split_goal_1 l state hs).2
    | exact proof_of_reverse_entail_wit_1_split_goal_1 l
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_entail_wit_3 := by
  right
  intro l v l1 l2 l2_new vdata PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_reverse_entail_wit_3_split_goal_1 l v l1 l2 l2_new vdata PreH1 PreH2 PreH3 state hs
    | exact (proof_of_reverse_entail_wit_3_split_goal_1 l v l1 l2 l2_new vdata PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_reverse_entail_wit_3_split_goal_1 l v l1 l2 l2_new vdata PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_return_wit_1 := by
  right
  intro l v l1 l2 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2
    | exact proof_of_reverse_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style1_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_entail_wit_1 := by
  right
  intro l state hs
  repeat' first
    | exact proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 l state hs
    | exact (proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 l state hs).2
    | exact proof_of_reverse_alter_style1_entail_wit_1_split_goal_1 l
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style1_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_entail_wit_3 := by
  right
  intro l v l1 l2 x xs PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_reverse_alter_style1_entail_wit_3_split_goal_1 l v l1 l2 x xs PreH1 PreH2 PreH3 state hs
    | exact (proof_of_reverse_alter_style1_entail_wit_3_split_goal_1 l v l1 l2 x xs PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_reverse_alter_style1_entail_wit_3_split_goal_1 l v l1 l2 x xs PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style1_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_return_wit_1 := by
  right
  intro l v l1 l2 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style1_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style2_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_entail_wit_1 := by
  right
  intro l state hs
  repeat' first
    | exact proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 l state hs
    | exact (proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 l state hs).2
    | exact proof_of_reverse_alter_style2_entail_wit_1_split_goal_1 l
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style2_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_entail_wit_3 := by
  right
  intro l l1 l2 v_inv x xs PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_reverse_alter_style2_entail_wit_3_split_goal_1 l l1 l2 v_inv x xs PreH1 PreH2 PreH3 state hs
    | exact (proof_of_reverse_alter_style2_entail_wit_3_split_goal_1 l l1 l2 v_inv x xs PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_reverse_alter_style2_entail_wit_3_split_goal_1 l l1 l2 v_inv x xs PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style2_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_return_wit_1 := by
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

theorem proof_of_reverse_alter_style3_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_entail_wit_2 := by
  right
  intro l p v w PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_reverse_alter_style3_entail_wit_2_split_goal_1 l p v w PreH1 PreH2 PreH3 state hs
    | exact (proof_of_reverse_alter_style3_entail_wit_2_split_goal_1 l p v w PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_reverse_alter_style3_entail_wit_2_split_goal_1 l p v w PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style3_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_entail_wit_4 := by
  right
  intro l v l1 l2 l2_new vdata PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 l v l1 l2 l2_new vdata PreH1 PreH2 PreH3 state hs
    | exact (proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 l v l1 l2 l2_new vdata PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_reverse_alter_style3_entail_wit_4_split_goal_1 l v l1 l2 l2_new vdata PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_reverse_alter_style3_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_return_wit_1 := by
  right
  intro l v l1 l2 PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style3_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_1 l v l1 l2 PreH1 PreH2
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs
    | exact (proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2 state hs).2
    | exact proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial l v l1 l2 PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_entail_wit_2 := by
  right
  intro l1 x a l1n PreH1 PreH2 state hs
  repeat' first
    | exact proof_of_append_entail_wit_2_split_goal_1 l1 x a l1n PreH1 PreH2 state hs
    | exact (proof_of_append_entail_wit_2_split_goal_1 l1 x a l1n PreH1 PreH2 state hs).2
    | exact proof_of_append_entail_wit_2_split_goal_1 l1 x a l1n PreH1 PreH2
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_entail_wit_4 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst t_next l1b
  sep_apply (sllseg_len1 t t_data u (by assumption))
  sep_apply (sllseg_sllseg x t u l1a [t_data])
  Exists (l1a ++ [t_data]) l1b_new udata unext
  entailer!
  simp_all only [List.append_assoc, List.cons_append, List.nil_append]

theorem proof_of_append_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_return_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sll_zero u l1b (by assumption))
  pureIntros
  subst l1b l1
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  sep_apply_r_atomic (sllseg_sll x t l1a (t_data :: l2))
  cancel (sllseg x t l1a)
  rw [sll.eq_2]
  Exists y
  entailer!

theorem proof_of_append_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_return_wit_2 := by
  right
  intro l1 l2 x PreH1 state hs
  repeat' first
    | exact proof_of_append_return_wit_2_split_goal_1 l1 l2 x PreH1 state hs
    | exact (proof_of_append_return_wit_2_split_goal_1 l1 l2 x PreH1 state hs).2
    | exact proof_of_append_return_wit_2_split_goal_1 l1 l2 x PreH1
    | exact proof_of_append_return_wit_2_split_goal_spatial l1 x PreH1 state hs
    | exact (proof_of_append_return_wit_2_split_goal_spatial l1 x PreH1 state hs).2
    | exact proof_of_append_return_wit_2_split_goal_spatial l1 x PreH1
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_long_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_entail_wit_2 := by
  right
  intro l1 x xn a l1b PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_append_long_entail_wit_2_split_goal_1 l1 x a l1b xn PreH1 PreH2 PreH3 state hs
    | exact (proof_of_append_long_entail_wit_2_split_goal_1 l1 x a l1b xn PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_append_long_entail_wit_2_split_goal_1 l1 x a l1b xn PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_long_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_entail_wit_4 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  subst t_next l1c
  sep_apply (sllseg_len1 t b u (by assumption))
  sep_apply (sllseg_sllseg x t u l1a [b])
  Exists (l1a ++ [b]) c l1d un
  entailer!
  all_goals simp_all only [List.append_assoc, List.cons_append, List.nil_append]

theorem proof_of_append_long_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_return_wit_1 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sll_zero u l1c (by assumption))
  pureIntros
  subst l1c l1
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  sep_apply_r_atomic (sllseg_sll x t l1a (b :: l2))
  cancel (sllseg x t l1a)
  rw [sll.eq_2]
  Exists y
  entailer!

theorem proof_of_append_long_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_return_wit_2 := by
  right
  intro l1 l2 x a l1b xn PreH1 PreH2 PreH3 state hs
  repeat' first
    | exact proof_of_append_long_return_wit_2_split_goal_1 l1 l2 x a l1b xn PreH1 PreH2 PreH3 state hs
    | exact (proof_of_append_long_return_wit_2_split_goal_1 l1 l2 x a l1b xn PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_append_long_return_wit_2_split_goal_1 l1 l2 x a l1b xn PreH1 PreH2 PreH3
    | exact proof_of_append_long_return_wit_2_split_goal_spatial l1 x a l1b xn PreH1 PreH2 PreH3 state hs
    | exact (proof_of_append_long_return_wit_2_split_goal_spatial l1 x a l1b xn PreH1 PreH2 PreH3 state hs).2
    | exact proof_of_append_long_return_wit_2_split_goal_spatial l1 x a l1b xn PreH1 PreH2 PreH3
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_append_long_return_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_return_wit_3 := by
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

theorem proof_of_append_2p_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_2p_entail_wit_1 := by
  left
  pre_process
  Exists ([] : List Int) l1
  simp only [sllbseg, List.nil_append]
  entailer!

theorem proof_of_append_2p_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_2p_entail_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sll_not_zero ptvv l1b PreH2)
  Intros q a xs
  sep_apply (sllbseg_len1 ptv ptvv a PreH2)
  sep_apply (sllbseg_sllbseg &("x") ptv (next_addr ptvv) l1a [a])
  Exists (l1a ++ [a]) xs q
  entailer!
  all_goals subst_vars; simp_all only [List.append_assoc, List.cons_append, List.nil_append]

theorem proof_of_append_2p_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_2p_entail_wit_3 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sll_zero ptvv l1b (by assumption))
  pureIntros
  subst l1b
  simp only [List.append_nil] at *
  subst l1
  sep_apply (sllbseg_2_sllseg &("x") ptv y l1a)
  Intros presv
  Exists presv
  entailer!

theorem proof_of_append_2p_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_2p_return_wit_1 := by
  right
  intro l1 l2 y presv state hs
  repeat' first
    | exact proof_of_append_2p_return_wit_1_split_goal_spatial l1 l2 y presv state hs
    | exact (proof_of_append_2p_return_wit_1_split_goal_spatial l1 l2 y presv state hs).2
    | exact proof_of_append_2p_return_wit_1_split_goal_spatial l1 l2 y presv
    | exact hs
    | exact hs.2
    | constructor

end SimpleC.EE.QCP_demos_LLM.generated.sll_proof_manual
