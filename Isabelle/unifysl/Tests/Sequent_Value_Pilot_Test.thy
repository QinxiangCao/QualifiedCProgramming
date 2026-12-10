theory Sequent_Value_Pilot_Test
  imports Unifysl.MinimumTheoryOfSequentCalculus
begin

text \<open>The three predicates accept arbitrary function-valued dictionaries,
  without class constraints, a new locale, or a proof of any sequent law.\<close>

definition choose_derivable :: "bool \<Rightarrow> bool logic_context \<Rightarrow> bool \<Rightarrow> bool" where
  "choose_derivable b = (if b then (\<lambda>_ _. True) else (\<lambda>_ x. x))"

lemma dictionary_selection_observable:
  "DeductionMP (choose_derivable b) (\<lambda>_ _. True) \<longleftrightarrow> b"
  by (cases b; auto simp: choose_derivable_def DeductionMP_def)

lemma source_property_equations:
  "DeductionMP D I \<longleftrightarrow> (\<forall>Phi x y. D Phi x \<longrightarrow> D Phi (I x y) \<longrightarrow> D Phi y)"
  "DeductionImpIntro D I \<longleftrightarrow> (\<forall>Phi x y. D (insert x Phi) y \<longrightarrow> D Phi (I x y))"
  "DeductionImpElim D I \<longleftrightarrow> (\<forall>Phi x y. D Phi (I x y) \<longrightarrow> D (insert x Phi) y)"
  by (simp_all add: DeductionMP_def DeductionImpIntro_def DeductionImpElim_def)

ML \<open>
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
      else error "Property definition acquired a law premise")
    [@{thm DeductionMP_def}, @{thm DeductionImpIntro_def}, @{thm DeductionImpElim_def}];
  val _ = if Locale.defined @{theory}
    "MinimumTheoryOfSequentCalculus.MinimumSequent_Operations"
    then error "Obsolete wrapper locale is still present" else ();
\<close>

lemma generated_reflexivity_still_available:
  "DeductionMP D I \<equiv> DeductionMP D I"
  "DeductionImpIntro D I \<equiv> DeductionImpIntro D I"
  "DeductionImpElim D I \<equiv> DeductionImpElim D I"
  by (rule reflexive)+

end
