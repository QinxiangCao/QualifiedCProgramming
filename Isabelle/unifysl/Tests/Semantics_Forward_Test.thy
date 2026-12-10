theory Semantics_Forward_Test
  imports Unifysl.PropositionalTrivial Unifysl.PropositionalKripke
    Unifysl.Bijection Unifysl.ModelConstrEX Unifysl.ModelConstrALL
begin

interpretation eq_sem: MinimumKripke.Semantics "(=) :: bool \<Rightarrow> bool \<Rightarrow> bool"
  by unfold_locales

interpretation total_sem: MinimumKripke.Semantics "\<lambda>(_::bool) (_::bool). True"
  by unfold_locales

lemma named_relation_instances:
  "eq_sem.impp UNIV {True} {} = {False}"
  "total_sem.impp UNIV {True} {} = {}"
  unfolding eq_sem.impp_def total_sem.impp_def kripke_impp_on_def by auto

lemma local_carrier_closure:
  assumes "reflp_on W (=) \<and> transp_on W (=)"
    "upwards_closed_Kdenote_on W (=) X"
    "upwards_closed_Kdenote_on W (=) Y"
  shows "upwards_closed_Kdenote_on W (=) (eq_sem.impp W X Y)"
  by (rule eq_sem.impp_closed_on[OF assms])

lemma trivial_direction:
  "Trivial.Semantics.impp ({True} :: bool set) {} = {False}"
  unfolding Trivial.Semantics.impp_def by auto

lemma empty_world_guard:
  "MinimumKripke.SemanticsMono.impp (=) ({} :: bool set) UNIV UNIV = {}"
  unfolding MinimumKripke.SemanticsMono.impp_def MinimumKripke.Semantics.impp_def kripke_impp_on_def by auto

lemma independent_relations:
  "MinimumKripke.SemanticsMono.impp (=) UNIV {True} {} = {False}"
  "MinimumKripke.SemanticsMono.impp (\<lambda>_ _. True) UNIV {True} {} = {}"
  unfolding MinimumKripke.SemanticsMono.impp_def MinimumKripke.Semantics.impp_def kripke_impp_on_def by auto

lemma distinct_carriers:
  "MinimumKripke.SemanticsMono.impp (=) {True} UNIV UNIV = {True}"
  "MinimumKripke.SemanticsMono.impp (=) {False} UNIV UNIV = {False}"
  unfolding MinimumKripke.SemanticsMono.impp_def MinimumKripke.Semantics.impp_def kripke_impp_on_def by auto

lemma mono_validity:
  assumes "reflp_on W R \<and> transp_on W R"
    "valid_MonoEnsemble W R X" "valid_MonoEnsemble W R Y"
  shows "valid_MonoEnsemble W R (MinimumKripke.SemanticsMono.impp R W X Y)"
    "valid_MonoEnsemble W R (PropositionalKripke.SemanticsMono.andp W X Y)"
    "valid_MonoEnsemble W R (PropositionalKripke.SemanticsMono.orp W X Y)"
    "valid_MonoEnsemble W R (PropositionalKripke.SemanticsMono.falsep W)"
  using assms by (auto intro: SemanticsMono_impp_valid SemanticsMono_andp_valid
      SemanticsMono_orp_valid SemanticsMono_falsep_valid)

lemma bijection_selection:
  "valid_bijection (if flag then (bijection_refl :: (bool,bool) bijection)
     else bijection_sym bijection_refl)"
  by (auto intro: bijection_refl_valid bijection_sym_valid)

lemma quantifier_binder_types:
  "ModelConstrEX.Model2Exp (\<lambda>b::bool. if b then {0::nat} else {}) = {0}"
  "ModelConstrEX.Model2Exp (\<lambda>n::nat. {n}) = UNIV"
  "ModelConstrALL.Model2All (\<lambda>n::nat. {0::nat}) = {0}"
  unfolding ModelConstrEX.Model2Exp_def ModelConstrALL.Model2All_def
  by auto

ML \<open>
val _ = List.app (fn name => if Locale.defined @{theory} name then ()
  else error ("Parameterized module locale missing: " ^ name))
  ["MinimumKripke.Semantics", "MinimumKripke.SemanticsMono"];
val _ = if Locale.defined @{theory} "Base.Semantics" then ()
  else error "The genuine source Semantics class was removed";
val _ = @{thm MinimumKripke.Semantics.impp_closed};
val _ = @{thm MinimumKripke.Semantics.impp_closed_on};
val definitions = @{thms Trivial.Semantics.impp_def
  PropositionalTrivial.Semantics.andp_def PropositionalTrivial.Semantics.orp_def
  PropositionalTrivial.Semantics.falsep_def PropositionalTrivial.Semantics.truep_def
  PropositionalTrivial.Semantics.iffp_def PropositionalTrivial.Semantics.negp_def
  MinimumKripke.SemanticsMono.impp_def PropositionalKripke.SemanticsMono.andp_def
  PropositionalKripke.SemanticsMono.orp_def PropositionalKripke.SemanticsMono.falsep_def};
val _ = if forall (fn th => Thm.nprems_of th = 0) definitions then ()
  else error "A computation definition acquired a law premise";
val removed = ["Trivial.semantics_impp", "PropositionalTrivial.semantics_andp",
  "PropositionalTrivial.semantics_orp", "PropositionalTrivial.semantics_falsep",
  "PropositionalTrivial.semantics_truep", "PropositionalTrivial.semantics_iffp",
  "PropositionalTrivial.semantics_negp", "MinimumKripke.SemanticsMono_impp",
  "PropositionalKripke.SemanticsMono_andp", "PropositionalKripke.SemanticsMono_orp",
  "PropositionalKripke.SemanticsMono_falsep"];
val _ = List.app (fn name => if can (Sign.the_const_type @{theory}) name
  then error ("Removed implementation API restored: " ^ name) else ()) removed;
\<close>

end
