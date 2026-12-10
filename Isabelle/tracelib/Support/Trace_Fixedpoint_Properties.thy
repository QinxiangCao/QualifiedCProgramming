theory Trace_Fixedpoint_Properties
  imports MonadLib.StateRelHoare Trace_Common_Support
begin

definition refinement_property :: "('p::order\<Rightarrow>bool) \<Rightarrow> 'p \<Rightarrow> bool" where
  "refinement_property P M \<longleftrightarrow> (\<forall>W. W\<le>M \<longrightarrow> P W)"

lemma refinement_property_weaken:
  "W\<le>M \<Longrightarrow> refinement_property P M \<Longrightarrow> refinement_property P W"
  unfolding refinement_property_def by (meson order_trans)

lemma refinement_Hoare_iff:
  "refinement_property (\<lambda>W. \<forall>a l. Hoare (P a l) (W a) (Q a l)) M \<longleftrightarrow>
    (\<forall>a l. Hoare (P a l) (M a) (Q a l))"
  unfolding refinement_property_def Hoare_def le_fun_def le_bool_def
  by blast

lemma refinement_Hoare_intro:
  fixes P :: "'a\<Rightarrow>'l\<Rightarrow>'s\<Rightarrow>bool" and Q :: "'a\<Rightarrow>'l\<Rightarrow>'r\<Rightarrow>'s\<Rightarrow>bool"
  assumes H: "\<And>a l. Hoare (P a l) (M a) (Q a l)"
  shows "refinement_property (\<lambda>W. \<forall>a l. Hoare (P a l) (W a) (Q a l)) M"
  unfolding refinement_Hoare_iff using H by blast

lemma refinement_funcspec_iff:
  "refinement_property (\<lambda>W. monad_sat_funcspec W fs) M \<longleftrightarrow> monad_sat_funcspec M fs"
  unfolding refinement_property_def monad_sat_funcspec_def Hoare_def le_fun_def le_bool_def
  by blast

theorem Hoare_fix_properties:
  fixes F :: "('a\<Rightarrow>('s,'r) program) \<Rightarrow> 'a\<Rightarrow>('s,'r) program"
  assumes known: "list_all (\<lambda>P. refinement_property P (function_Rec F)) properties"
    and step: "\<And>W. list_all (\<lambda>P. refinement_property P W) properties \<Longrightarrow>
      (\<And>a (l::unit). Hoare (P a) (W a) (Q a)) \<Longrightarrow>
      (\<And>a (l::unit). Hoare (P a) (F W a) (Q a))"
  shows "Hoare (P a) (function_Rec F a) (Q a)"
proof -
  have included: "((F ^^ n) Orderings.bot)\<le>function_Rec F" for n
    unfolding le_fun_def le_bool_def function_Rec_native_iff by blast
  have prior: "list_all (\<lambda>P. refinement_property P ((F ^^ n) Orderings.bot)) properties" for n
    using known refinement_property_weaken[OF included[of n]] unfolding list_all_iff by blast
  have finite: "Hoare (P a) (((F ^^ n) Orderings.bot) a) (Q a)" for n a
  proof (induction n arbitrary: a)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n)
    have next_step: "Hoare (P a) (F ((F ^^ n) Orderings.bot) a) (Q a)"
      by (rule step[OF prior]) (use Suc.IH in blast)
    show ?case using next_step by (simp only: funpow.simps comp_apply)
  qed
  show ?thesis using finite unfolding Hoare_def function_Rec_native_iff by blast
qed

ML_file "Trace_Fixedpoint_Methods.ML"

end
