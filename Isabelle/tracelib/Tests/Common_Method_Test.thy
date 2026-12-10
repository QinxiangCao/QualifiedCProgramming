theory Common_Method_Test
  imports TraceLib.CommonTactics
begin

context EqDec
begin

lemma selected_reflexive_update: "t_set m k v k = v"
  by (equiv_dec_refl k)

lemma selected_update_split:
  "t_set m u v k = (if u=k then v else m k)"
  by (equiv_dec_simpl u k)

end

lemma unlawful_dictionary_rejected:
  fixes D :: "'a eq_decision"
  shows True
  apply (fails \<open>equiv_dec_refl k\<close>)
  by simp

lemma conjunction_depth:
  assumes A B C
  shows "A\<and>B\<and>C"
  apply (split_r 2)
  subgoal by (rule assms(1))
  subgoal by (rule assms(2))
  subgoal by (rule assms(3))
  done

lemma choice_disjunction:
  "Hoare P
    (choice (Monad.ret state_rel_monad ()) (Monad.ret state_rel_monad ()))
    (\<lambda>_ s. Q s\<or>R s)"
  if "\<And>s. P s\<Longrightarrow>Q s" and "\<And>s. P s\<Longrightarrow>R s"
  apply hoare_auto_s_disj
  done

end
