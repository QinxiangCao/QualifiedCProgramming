theory Set_Branch_Test
  imports MonadLib.SetMonad
begin

lemma set_dictionary:
  "Monad.bind set_monad (\<lambda>x::nat. x=1 \<or> x=2) (\<lambda>x. SetMonad.ret (x+1)) 3"
  "\<not> Monad.bind set_monad (\<lambda>x::nat. x=1) (\<lambda>x. SetMonad.ret (x+1)) 3"
  by (auto simp: set_monad_def SetMonad.bind_def SetMonad.ret_def)

lemma list_iteration_order:
  "list_iter (\<lambda>x a::nat. SetMonad.ret (10*a+x)) [1,2,3] 0 = SetMonad.ret 123"
  by (simp add: SetMonad.bind_def SetMonad.ret_def fun_eq_iff)

lemma range_invariant:
  "SetHoare.Hoare (range_iter 0 3 (\<lambda>i a::nat. SetMonad.ret (a+1)) 0) (\<lambda>a. a=3)"
  apply (rule SetHoare.Hoare_range_iter[where P="\<lambda>i a. a=i"])
  by (auto simp: SetHoare.Hoare_def SetMonad.ret_def)

lemma early_break_invariant:
  "SetHoare.Hoare (range_iter_break 0 3 (\<lambda>i a::nat. if i=1 then break (42::int) else continue (a+1)) 0)
    (\<lambda>res. case res of by_continue a \<Rightarrow> a=3 | by_break b \<Rightarrow> b=42)"
  apply (rule SetHoare.Hoare_range_iter_break'[where P="\<lambda>i a. a=i" and Q="\<lambda>b. b=42"])
  by (auto simp: SetHoare.Hoare_def SetBasic.continue_def SetBasic.break_def SetMonad.ret_def)

lemma no_continuity_premise_in_safety:
  assumes step: "\<And>W a. (\<And>a. P a \<Longrightarrow> SetHoare.Hoare (W a) (Q a)) \<Longrightarrow>
    P a \<Longrightarrow> SetHoare.Hoare (F W a) (Q a)"
    and initial: "P a"
  shows "SetHoare.Hoare (function_Rec F a) (Q a)"
  by (rule SetHoare.Hoare_Rec[where P=P and Q=Q and F=F and a=a]) (rule step, assumption, assumption, rule initial)

lemma choice_is_demonic_for_safety:
  "\<not> SetHoare.Hoare (choice (SetMonad.ret (0::nat)) (SetMonad.ret 1)) (\<lambda>x. x=0)"
  by (simp add: SetHoare.Hoare_def choice_def SetMonad.ret_def)

lemma empty_recursion:
  "program_Rec (\<lambda>W::nat program. W) = (\<lambda>_. False)"
  "program_Rec (\<lambda>W::nat program. \<lambda>_. False) = (\<lambda>_. False)"
proof -
  show "program_Rec (\<lambda>W::nat program. W) = (\<lambda>_. False)"
    by (auto simp: SetsFixedpoints_Operations.Rec_def Lfix_data_equation fun_eq_iff SUP_apply bot_fun_def bot_bool_def
        id_funpow[unfolded id_def])
  show "program_Rec (\<lambda>W::nat program. \<lambda>_. False) = (\<lambda>_. False)"
    apply (subst FixpointLib.native_Rec_unfold)
     apply (rule FixpointLib.native_const)
    by simp
qed

lemma endless_continue_has_no_result:
  "repeat_break (\<lambda>a::nat. continue a) a = (\<lambda>_::int. False)"
proof -
  have step: "SetBasic.repeat_break_f (\<lambda>a::nat. continue a) = (id :: (nat \<Rightarrow> int program) \<Rightarrow> nat \<Rightarrow> int program)"
    by (auto simp: SetBasic.repeat_break_f_def SetBasic.continue_def SetMonad.bind_def
        SetMonad.ret_def fun_eq_iff id_def)
  show ?thesis by (auto simp: SetBasic.repeat_break_def step SetsFixedpoints_Operations.Rec_def
      Lfix_data_equation fun_eq_iff SUP_apply bot_fun_def bot_bool_def)
qed

context includes setprog_scope
begin
lemma set_syntax_choice:
  "CHOOSE {return (1::nat) | return 2 | return 3} = (\<lambda>x. x=1 \<or> x=2 \<or> x=3)"
  "CHOOSE {return (1::nat) | return 2 | return 3 | return 4 | return 5 | return 6} 6"
  by (auto simp: choice_def SetMonad.ret_def fun_eq_iff)
lemma set_syntax_repeat:
  "(REPEAT a FROM (0::nat) DO BREAK (a+1) END) = repeat_break (\<lambda>a. break (a+1)) 0" by simp
lemma set_syntax_tuple:
  "(REPEAT (a,b) FROM ((0::nat),(1::nat)) DO NEXT (a+1,b) END) =
    repeat_break (\<lambda>(a,b). continue (a+1,b)) ((0::nat),(1::nat))" by simp
lemma set_syntax_for:
  "(FOR i FROM 0 TO 3 WITH a := (0::nat) DO return (a+i) END) = range_iter 0 3 (\<lambda>i a. SetMonad.ret (a+i)) 0" by simp
lemma set_syntax_guard:
  "(assume True ;; return (1::nat)) = SetMonad.ret 1"
  by (auto simp: SetMonad.bind_def SetMonad.ret_def test_def fun_eq_iff)
end

lemma set_bind_method:
  assumes first: "SetHoare.Hoare c P" and rest: "\<And>a. P a \<Longrightarrow> SetHoare.Hoare (f a) Q"
  shows "SetHoare.Hoare (SetMonad.bind c f) Q"
  apply (SetHoare.hoare_bind first)
  by (rule rest)
lemma set_bind_wrong_rule:
  assumes first: "SetHoare.Hoare c P" and rest: "\<And>a. P a \<Longrightarrow> SetHoare.Hoare (f a) Q"
  shows "SetHoare.Hoare (SetMonad.bind c f) Q"
  apply (fails \<open>SetHoare.hoare_bind TrueI\<close>)
  apply (SetHoare.hoare_bind first)
  by (rule rest)
lemma set_conjunction_order:
  assumes A: "SetHoare.Hoare c A" and B: "SetHoare.Hoare c B" and C: "SetHoare.Hoare c C"
  shows "SetHoare.Hoare c (\<lambda>a. A a \<and> (B a \<and> C a))"
  apply SetHoare.hoare_conj
  apply (tactic \<open>fn st => if Method.detect_closure_state st orelse Thm.nprems_of st=3 then all_tac st
    else error "Set conjunction must leave three ordered atomic posts"\<close>)
  apply (rule A)
  apply (rule B)
  by (rule C)
lemma set_conjunction_failure:
  assumes H: "SetHoare.Hoare c Q" shows "SetHoare.Hoare c Q"
  apply (fails \<open>SetHoare.hoare_conj\<close>)
  by (rule H)
lemma step_stops_after_return_bind:
  "SetHoare.Hoare (SetMonad.bind (SetMonad.ret x) (\<lambda>a::nat. SetMonad.ret (a+1))) (\<lambda>a. a=x+1)"
  apply SetHoare.hoare_step
  by (rule SetHoare.Hoare_ret) simp
lemma auto_recurses_after_return_bind:
  "SetHoare.Hoare (SetMonad.bind (SetMonad.ret x) (\<lambda>a::nat. SetMonad.ret (a+1))) (\<lambda>a. a=x+1)"
  by SetHoare.hoare_auto
lemma step_rejects_unknown_program:
  assumes H: "SetHoare.Hoare c Q" shows "SetHoare.Hoare c Q"
  apply (fails \<open>SetHoare.hoare_step\<close>)
  apply (fails \<open>SetHoare.hoare_auto\<close>)
  by (rule H)
lemma set_monad_law:
  "SetMonad.bind (SetMonad.ret x) f = f x"
  apply SetHoare.monad_law
  by simp
lemma set_monad_equiv:
  "SetMonad.bind (SetMonad.bind c f) SetMonad.ret = SetMonad.bind c f"
  by SetHoare.monad_equiv
lemma set_intro_bound:
  "(\<lambda>x::nat. x=0) = (\<lambda>x. x=0)"
  apply SetHoare.intro_bound
  by simp
lemma set_hoare_apply:
  assumes H: "SetHoare.Hoare c Q"
  shows "SetHoare.Hoare (SetMonad.bind c SetMonad.ret) Q"
  by (SetHoare.hoare_apply H)
lemma set_rec_parameters:
  assumes step: "\<And>W a. (\<And>a. P a \<Longrightarrow> SetHoare.Hoare (W a) (Q a)) \<Longrightarrow>
    P a \<Longrightarrow> SetHoare.Hoare (F W a) (Q a)" and initial: "P a"
  shows "SetHoare.Hoare (function_Rec F a) (Q a)"
  apply (SetHoare.hoare_rec P Q)
   apply (rule step, assumption, assumption)
  by (rule initial)

context SetsFixedpoints_Context
begin
lemma set_generic_continuity:
  "Set_Fixpoint_Operations.mono_cont indexed_union included indexed_union equiv included (\<lambda>x. x)"
  by SetFixpointLib.mono_cont_auto
lemma set_generic_rec_left:
  "equiv (SetsFixedpoints_Operations.Rec empty indexed_union (\<lambda>_. y)) y"
  apply SetFixpointLib.unfold_rec
  by (rule Sets_equiv_refl)
lemma set_generic_rec_right:
  "equiv y (SetsFixedpoints_Operations.Rec empty indexed_union (\<lambda>_. y))"
  apply SetFixpointLib.unfold_rec
  by (rule Sets_equiv_refl)
lemma set_selected_fact:
  assumes H: "equiv (SetsFixedpoints_Operations.Rec empty indexed_union (\<lambda>_. y)) y"
  shows True
  apply (SetFixpointLib.unfold_rec in H)
  by (rule TrueI)
lemma set_selected_fact_entry:
  assumes H: "equiv y (SetsFixedpoints_Operations.Rec empty indexed_union (\<lambda>_. y))"
  shows True
  apply (SetFixpointLib.unfold_rec_in H)
  by (rule TrueI)
lemma set_wrong_continuity_goal:
  "equiv y y"
  apply (fails \<open>SetFixpointLib.mono_cont_auto\<close>)
  apply (fails \<open>SetFixpointLib.unfold_rec\<close>)
  by (rule Sets_equiv_refl)
end

end
