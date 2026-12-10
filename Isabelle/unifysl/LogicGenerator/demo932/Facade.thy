theory Facade
  imports "./Interface"
begin

text \<open>
  Rocq contract: Rocq/unifysl/LogicGenerator/demo932/Interface.v
  Rocq SHA-256: C4A1BF38812DE9D3DD9A21D57481D0590BAEE8EA61A29C4394B4168468173E96
  Lean reference: Lean/unifysl/Unifysl/LogicGenerator/demo932/Facade.lean
  Lean SHA-256: C5186057200846B0FA8211D99BCE81E731BFFCA9977B000643A8645A73C04EFC

  This is the supported QCP consumer entry point.  The locale inherits the
  complete 172-rule Interface; the named collection below is only the
  source-order projection currently consumed by QCP.
\<close>

locale demo932 = LogicTheoremSig' join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"

named_theorems demo932_qcp_rules

context demo932
begin

lemmas [demo932_qcp_rules] =
  derivable1s_coq_prop_r
  derivable1s_coq_prop_l
  derivable1_iter_sepcon_l
  derivable1_iter_sepcon_r
  derivable1s_allp_r
  derivable1s_allp_l
  derivable1s_exp_r
  derivable1s_exp_l
  logic_equiv_sepcon_emp
  logic_equiv_sepcon_comm
  logic_equiv_sepcon_assoc
  logic_equiv_andp_comm
  logic_equiv_andp_assoc
  logic_equiv_refl
  logic_equiv_trans
  derivable1_sepcon_emp_l
  derivable1_sepcon_emp_r
  derivable1s_wand_sepcon_adjoint
  derivable1_sepcon_comm
  derivable1_sepcon_assoc1
  derivable1_sepcon_mono
  derivable1_truep_intros
  derivable1_orp_intros1
  derivable1_orp_intros2
  derivable1_orp_elim
  derivable1_andp_elim1
  derivable1_andp_elim2
  derivable1_refl
  derivable1_trans
  logic_equiv_coq_prop_or
  logic_equiv_coq_prop_and
  derivable1s_coq_prop_andp_r
  derivables_false_coq_prop
  logic_equiv_andp_swap
  logic_equiv_sepcon_swap
  derivable1s_emp_l_unfold
  logic_equiv_sepcon_coq_prop_andp
  logic_equiv_coq_prop_andp_sepcon
  derivable1_wand_elim1
  derivable1_sepcon_iter_sepcon1
  derivable1_sepcon_iter_sepcon2

end

end
