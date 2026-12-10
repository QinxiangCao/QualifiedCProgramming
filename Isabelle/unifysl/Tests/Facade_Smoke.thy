theory Facade_Smoke
  imports Unifysl.Facade
begin

text \<open>The smoke test deliberately imports only the supported facade.\<close>

context demo932
begin

lemma facade_notation_gate:
  "(x -\<star>\<^sub>p y) \<star>\<^sub>p x |-- y"
  by (rule derivable1_wand_elim1)

lemma facade_tree_pos_constructor_gate:
  fixes x :: "'m Model_L"
  shows "(TheoryOfCancel.sepcon_pos
      (TheoryOfCancel.var_pos x None)
      (TheoryOfCancel.var_pos x None) :: 'm tree_pos)
    \<noteq> TheoryOfCancel.var_pos x None"
  by simp

thm derivable1s_coq_prop_r
thm derivable1s_coq_prop_l
thm derivable1_iter_sepcon_l
thm derivable1_iter_sepcon_r
thm derivable1s_allp_r
thm derivable1s_allp_l
thm derivable1s_exp_r
thm derivable1s_exp_l
thm logic_equiv_sepcon_emp
thm logic_equiv_sepcon_comm
thm logic_equiv_sepcon_assoc
thm logic_equiv_andp_comm
thm logic_equiv_andp_assoc
thm logic_equiv_refl
thm logic_equiv_trans
thm derivable1_sepcon_emp_l
thm derivable1_sepcon_emp_r
thm derivable1s_wand_sepcon_adjoint
thm derivable1_sepcon_comm
thm derivable1_sepcon_assoc1
thm derivable1_sepcon_mono
thm derivable1_truep_intros
thm derivable1_orp_intros1
thm derivable1_orp_intros2
thm derivable1_orp_elim
thm derivable1_andp_elim1
thm derivable1_andp_elim2
thm derivable1_refl
thm derivable1_trans
thm logic_equiv_coq_prop_or
thm logic_equiv_coq_prop_and
thm derivable1s_coq_prop_andp_r
thm derivables_false_coq_prop
thm logic_equiv_andp_swap
thm logic_equiv_sepcon_swap
thm derivable1s_emp_l_unfold
thm logic_equiv_sepcon_coq_prop_andp
thm logic_equiv_coq_prop_andp_sepcon
thm derivable1_wand_elim1
thm derivable1_sepcon_iter_sepcon1
thm derivable1_sepcon_iter_sepcon2

end

end
