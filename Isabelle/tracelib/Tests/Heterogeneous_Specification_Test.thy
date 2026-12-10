theory Heterogeneous_Specification_Test
  imports TraceLib.CommonTactics
begin

lemma independent_logical_variable_types:
  fixes M :: "'a\<Rightarrow>('s,'r) program"
    and P :: "'a\<Rightarrow>'v\<Rightarrow>'s\<Rightarrow>bool"
    and Q :: "'a\<Rightarrow>'v\<Rightarrow>'r\<Rightarrow>'s\<Rightarrow>bool"
    and U :: "'a\<Rightarrow>('v\<times>('e\<Rightarrow>bool))\<Rightarrow>'s\<Rightarrow>bool"
    and V :: "'a\<Rightarrow>('v\<times>('e\<Rightarrow>bool))\<Rightarrow>'r\<Rightarrow>'s\<Rightarrow>bool"
  assumes H: "\<And>a l. Hoare (P a l) (M a) (Q a l)"
    and J: "\<And>a l. Hoare (U a l) (M a) (V a l)"
  shows "list_all (\<lambda>p. refinement_property p M)
    [(\<lambda>W. \<forall>a l. Hoare (P a l) (W a) (Q a l)),
     (\<lambda>W. \<forall>a l. Hoare (U a l) (W a) (V a l))]"
proof -
  have first: "refinement_property (\<lambda>W. \<forall>a l. Hoare (P a l) (W a) (Q a l)) M"
    by (rule refinement_Hoare_intro) (rule H)
  have second: "refinement_property (\<lambda>W. \<forall>a l. Hoare (U a l) (W a) (V a l)) M"
    by (rule refinement_Hoare_intro) (rule J)
  show ?thesis using first second by simp
qed

lemma existing_record_satisfaction_preserved:
  "refinement_property (\<lambda>W. monad_sat_funcspec W fs) M \<longleftrightarrow> monad_sat_funcspec M fs"
  by (rule refinement_funcspec_iff)

definition recursive_identity :: "('a\<Rightarrow>('s,unit) program)\<Rightarrow>'a\<Rightarrow>('s,unit) program" where
  "recursive_identity W a = W a"

lemma auxiliary_specification:
  "Hoare (\<lambda>_::'s. True) (function_Rec recursive_identity a) (\<lambda>_ _. True)"
  unfolding Hoare_def by simp

lemma recursive_method_with_two_logical_types:
  "Hoare (\<lambda>_::'s. True) (function_Rec recursive_identity (a::'a)) (\<lambda>_ _. True)"
  apply (hoare_fix_nolv_fs_auto "'a")
   apply (forall_n 2)
    apply (hoare_fix_nolv_ls_auto auxiliary_specification "'v" recursive_identity)
   apply (hoare_fix_nolv_ls_auto auxiliary_specification "'v\<times>('e\<Rightarrow>bool)" recursive_identity)
  unfolding recursive_identity_def
  by assumption

lemma finite_specification_elimination:
  fixes M :: "'a\<Rightarrow>('s,'r) program"
  assumes H: "list_all (\<lambda>p. refinement_property p M)
    [(\<lambda>W. \<forall>a (l::'v). Hoare (P a l) (W a) (Q a l)),
     (\<lambda>W. \<forall>a (l::'e). Hoare (U a l) (W a) (V a l))]"
  shows "Hoare (P a (l::'v)) (M a) (Q a l) \<and> Hoare (U b (k::'e)) (M b) (V b k)"
  apply (unfold_Forall H)
  apply (rule conjI)
   apply (rule IHa)
  by (rule IHa0)

lemma unknown_tail_rejected:
  assumes H: "list_all P xs"
  shows True
  apply (fails \<open>unfold_Forall H\<close>)
  by simp

end
