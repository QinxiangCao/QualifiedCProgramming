import SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open SimpleC.EE.QCP_demos_LLM.sll_lib
open SimpleC.EE.QCP_demos_LLM.sll_insert_sort_lib


theorem proof_of_insertion_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  simp only [List.append_nil] at *
  subst l
  rw [upperbound_insert_nil a l1 (by assumption)]
  sep_apply_r_atomic (sllseg_sll resv node l1 [a])
  cancel (sllseg resv node l1)
  simp only [sll]
  Exists (0 : Int)
  entailer!

theorem proof_of_insertion_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_return_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  subst l
  rw [upperbound_insert_cons a l1 l0 x (by assumption) (by omega)]
  sep_apply_r_atomic (sllseg_sll resv node l1 (a :: x :: l0))
  cancel (sllseg resv node l1)
  simp only [sll]
  Exists u unext
  entailer!

theorem proof_of_insertion_sort_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_sort_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero p l2 (by assumption))
  pureIntros
  subst l2
  simp only [List.append_nil] at *
  entailer!

theorem proof_of_insertion_sort_return_wit_1_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_sort_return_wit_1_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero p l2 (by assumption))
  entailer!

theorem proof_of_insertion_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_entail_wit_1 := by
  left
  pre_process
  Exists ([] : List Int) l
  simp only [sllbseg]
  entailer!

theorem proof_of_insertion_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_entail_wit_2 := by
  letI : CEnv := SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  left
  pre_process
  sep_apply (sllbseg_len1 p2 p2_v x (by assumption))
  sep_apply (sllbseg_sllbseg &("res") p2 (next_addr p2_v) l1 [x])
  Exists (l1 ++ [x]) l0 y
  entailer!
  all_goals first
    | exact upperbound_app a l1 x (by assumption) (by assumption)
    | subst_vars; simp_all only [List.append_assoc, List.cons_append, List.nil_append]

theorem proof_of_insertion_entail_wit_3_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_entail_wit_3_1 := by
  LLM_pre_process (omega)
  letI : CEnv := sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sll_zero p2_v l2 (by assumption))
  pureIntros
  subst p2_v l2
  Left
  Exists l1
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> assumption

theorem proof_of_insertion_entail_wit_4_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_entail_wit_4_1 := by
  LLM_pre_process (omega)
  letI : CEnv := sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllbseg_2_sllseg &("res") p2 node l1)
  Intros resv
  Left
  Exists resv l1
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> assumption

theorem proof_of_insertion_entail_wit_4_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_entail_wit_4_2 := by
  LLM_pre_process (omega)
  letI : CEnv := sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  sep_apply (sllbseg_2_sllseg &("res") p2 node l1)
  Intros resv
  Right
  Exists resv l1 x l0 u unext
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial <;> assumption

theorem proof_of_insertion_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_return_wit_1 := by
  right
  intro l a node resv l1 PreH1 PreH2 PreH3 PreH4 PreH5 state hs
  repeat' first
    | exact proof_of_insertion_return_wit_1_split_goal_spatial l a node resv l1 PreH1 PreH2 PreH3 PreH4 PreH5 state hs
    | exact (proof_of_insertion_return_wit_1_split_goal_spatial l a node resv l1 PreH1 PreH2 PreH3 PreH4 PreH5 state hs).2
    | exact proof_of_insertion_return_wit_1_split_goal_spatial l a node resv l1 PreH1 PreH2 PreH3 PreH4 PreH5
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insertion_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_return_wit_2 := by
  right
  intro l a node resv l1 x l0 u unext PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
  repeat' first
    | exact proof_of_insertion_return_wit_2_split_goal_spatial l a node resv l1 x l0 u unext PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs
    | exact (proof_of_insertion_return_wit_2_split_goal_spatial l a node resv l1 x l0 u unext PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 state hs).2
    | exact proof_of_insertion_return_wit_2_split_goal_spatial l a node resv l1 x l0 u unext PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9
    | exact hs
    | exact hs.2
    | constructor

theorem proof_of_insertion_sort_entail_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_sort_entail_wit_1 := by
  left
  pre_process
  Exists ([] : List Int) ([] : List Int) l
  simp only [sll.eq_1]
  entailer!

theorem proof_of_insertion_sort_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_sort_entail_wit_2 := by
  LLM_pre_process (omega)
  letI : CEnv := sll_insert_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type
  Exists l0_3 (l1 ++ [x]) l0_2
  sep_apply (store_ptr_undef_store_ptr naive_C_Rules &("q") y)
  split_pure_spatial
  · cancel
    LLM_pre_process (assumption)
  split_pures <;> dump_pre_spatial
  all_goals first
    | subst l0_3; exact increasing_insert x _ (by assumption)
    | subst l0_3; exact (PreH5.append_right [x]).trans (perm_insert x _)
    | subst_vars; simp_all only [List.append_assoc, List.cons_append, List.nil_append]

theorem proof_of_insertion_sort_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_goal.insertion_sort_return_wit_1 := by
  right
  intro l p l0 l1 l2 PreH1 PreH2 PreH3 PreH4 state hs
  repeat' first
    | exact proof_of_insertion_sort_return_wit_1_split_goal_1 l p l0 l1 l2 PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_insertion_sort_return_wit_1_split_goal_1 l p l0 l1 l2 PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_insertion_sort_return_wit_1_split_goal_1 l p l0 l1 l2 PreH1 PreH2 PreH3 PreH4
    | exact proof_of_insertion_sort_return_wit_1_split_goal_spatial l p l0 l1 l2 PreH1 PreH2 PreH3 PreH4 state hs
    | exact (proof_of_insertion_sort_return_wit_1_split_goal_spatial l p l0 l1 l2 PreH1 PreH2 PreH3 PreH4 state hs).2
    | exact proof_of_insertion_sort_return_wit_1_split_goal_spatial l p l0 l1 l2 PreH1 PreH2 PreH3 PreH4
    | exact hs
    | exact hs.2
    | constructor

end SimpleC.EE.QCP_demos_LLM.generated.sll_insert_sort_proof_manual
