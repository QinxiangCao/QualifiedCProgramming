theory Context_API_Test
  imports Unifysl.Facade Unifysl.OSAGenerators
begin

lemma unit_normal_arbitrary_bool_instance:
  "EmpDefinition_Unit (\<lambda>b::bool. b) (Unit.Unit2Emp (\<lambda>b::bool. b))"
  by (rule Unit.Unit2Emp_Normal)

lemma unit_normal_old_algebraic_specialization:
  "EmpDefinition_Unit (\<lambda>x::'a::algebraic_semidom. x dvd 1)
    (Unit.Unit2Emp (\<lambda>x::'a. x dvd 1))"
  by (rule Unit.Unit2Emp_Normal)

lemma explicit_soundness_interfaces:
  "provable_sound P S MC \<longleftrightarrow> (\<forall>x. P x \<longrightarrow> Semantics.valid S MC x)"
  "derivable_sound D S MC \<longleftrightarrow> (\<forall>Phi x. D Phi x \<longrightarrow> Semantics.consequence S MC Phi x)"
  "weakly_complete P S MC \<longleftrightarrow> (\<forall>x. Semantics.valid S MC x \<longrightarrow> P x)"
  "strongly_complete D S MC \<longleftrightarrow> (\<forall>Phi x. Semantics.consequence S MC Phi x \<longrightarrow> D Phi x)"
  by (simp_all add: provable_sound_def derivable_sound_def weakly_complete_def strongly_complete_def)

lemma explicit_semantics_instances_independent:
  "provable_sound (\<lambda>(_::bool). True) (\<lambda>_ (_::nat). True) (\<lambda>_. True) \<and>
    \<not> provable_sound (\<lambda>(_::bool). True) (\<lambda>_ (_::nat). False) (\<lambda>_. True)"
  by (simp add: provable_sound_def Semantics.valid_def Semantics.satisfies_def)

ML \<open>
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
    else error "explicit soundness definition acquired a law premise")
    [@{thm provable_sound_def}, @{thm derivable_sound_def},
     @{thm weakly_complete_def}, @{thm strongly_complete_def}];
\<close>

context
  fixes d :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool"
begin

interpretation D: Derivable d .

text \<open>All seven exported sequent properties must denote propositions after
  selecting the operation instance, even alongside another interpretation.\<close>

interpretation Other: Derivable "\<lambda>_ _. False" .

lemma sequent_property_instance_types:
  "D.DerivableRefl = Derivable.DerivableRefl d"
  "D.DeductionWeaken = Derivable.DeductionWeaken d"
  "D.DerivableAssu = Derivable.DerivableAssu d"
  "D.DeductionSubst1 = Derivable.DeductionSubst1 d"
  "D.DeductionSubst = Derivable.DeductionSubst d"
  "D.DerivableFiniteWitnessed = Derivable.DerivableFiniteWitnessed d"
  "D.ContextualDerivableFiniteWitnessed = Derivable.ContextualDerivableFiniteWitnessed d"
  by (rule refl)+

lemma sequent_instance_contextual_witness:
  assumes B: "BasicSequentCalculus d"
    and F: "FiniteWitnessedSequentCalculus d"
    and step: "d (\<Phi> \<union> \<Psi>) y"
  shows "\<exists>xs. list_all (\<lambda>x. x \<in> \<Psi>) xs \<and> d (\<Phi> \<union> set xs) y"
  by (rule BasicSequentCalculus.contextual_derivable_finite_witnessed[OF B F step])

end

context Base.Semantics
begin

lemma satisfies_context_unfold:
  "satisfies m x \<longleftrightarrow> denotation x m"
  by (simp add: Base.Semantics.satisfies_def)

lemma valid_context_unfold:
  "valid MC x \<longleftrightarrow> (\<forall>m. MC m \<longrightarrow> satisfies m x)"
  by (simp add: Base.Semantics.valid_def)

end

context KripkeSemantics
begin

lemma Kdenotation_context_typed:
  "Kdenotation M x \<subseteq> Kworlds M"
  by (rule Kdenotation_typed)

end

context MinimumLanguage
begin

lemma multi_imp_context_unfold:
  "multi_imp xs y = foldr impp xs y"
  by (simp add: MinimumLanguage.multi_imp_def)

end

context OrderedSA_Operations
begin

lemma local_increasing_prime_elimination:
  assumes "reflp R" and "increasing' m"
  shows "increasing m"
  by (rule incr_incr'[OF assms])

lemma local_discrete_increasing_unit:
  assumes "reflp R" and "IdentityKripkeIntuitionisticModel R"
  shows "increasing e \<longleftrightarrow> unit_element e"
  by (rule disc_incr_unit[OF assms])

end

ML \<open>
  val rules = [@{thm OrderedSA_Operations.incr_incr'},
    @{thm OrderedSA_Operations.disc_incr_unit}];
  val _ = List.app (fn th => if Thm.nprems_of th = 2 then ()
    else error "OrderedSA operation theorem acquired extra locale premises") rules;
  val _ = if null (Thm_Deps.all_oracles rules) then ()
    else error "OrderedSA operation theorem oracle";
  val _ = List.app (fn name =>
    if can (Proof_Context.get_thm @{context}) name then
      error ("Legacy OrderedSA theorem alias: " ^ name) else ())
    ["OrderedSA.incr_incr'", "OrderedSA.disc_incr_unit"];
\<close>

context Join
begin

lemma unit_element_context_unfold:
  "unit_element e \<longleftrightarrow> (\<forall>n n'. join e n n' \<longrightarrow> n = n')"
  by (simp add: Join.unit_element_def)

end

definition denotation_left :: "unit \<Rightarrow> bool \<Rightarrow> bool" where
  "denotation_left _ m \<longleftrightarrow> m"

definition denotation_right :: "unit \<Rightarrow> bool \<Rightarrow> bool" where
  "denotation_right _ m \<longleftrightarrow> \<not> m"

interpretation Left: Base.Semantics denotation_left .
interpretation Right: Base.Semantics denotation_right .

lemma distinct_semantics_instances:
  "Left.satisfies True () \<and> \<not> Right.satisfies True ()"
  by (simp add: Base.Semantics.satisfies_def denotation_left_def denotation_right_def)

definition worlds_left :: "(bool, bool) type_family" where
  "worlds_left M = (if M then {True} else {False})"

definition worlds_right :: "(bool, bool) type_family" where
  "worlds_right _ = {False}"

definition build_bool_model :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
  "build_bool_model _ w = w"

interpretation KML: Base.KripkeModel worlds_left build_bool_model .
interpretation KMR: Base.KripkeModel worlds_right build_bool_model .

context Base.KripkeModel
begin

lemma kripke_model_class_context_call:
  "KripkeModelClass H m \<Longrightarrow> KripkeModelClass H m"
  by assumption

end


lemma kripke_model_class_uses_selected_instance:
  "Base.KripkeModel.KripkeModelClass worlds_left build_bool_model
    (\<lambda>_. True) True"
  apply (simp only: Base.KripkeModel.KripkeModelClass.simps)
  apply (rule exI[where x=True])
  apply (rule exI[where x=True])
  apply (rule exI[where x="\<lambda>_. True"])
  by (simp add: worlds_left_def build_bool_model_def)

lemma distinct_kripke_model_instances:
  "\<not> Base.KripkeModel.KripkeModelClass worlds_right build_bool_model
    (\<lambda>_. True) True"
  by (simp add: Base.KripkeModel.KripkeModelClass.simps
      worlds_right_def build_bool_model_def)

definition join_left :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "join_left x y z \<longleftrightarrow> z = (x \<and> y)"

definition join_right :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "join_right x y z \<longleftrightarrow> z = (x \<or> y)"

interpretation JL: Join join_left .
interpretation JR: Join join_right .

lemma distinct_join_instances:
  "Join.unit_element join_left True \<and> \<not> Join.unit_element join_right True"
  by (auto simp: Join.unit_element_def join_left_def join_right_def)

definition relation_forward :: "bool Relation" where
  "relation_forward x y \<longleftrightarrow> (x \<longrightarrow> y)"

definition relation_reverse :: "bool Relation" where
  "relation_reverse x y \<longleftrightarrow> (y \<longrightarrow> x)"

interpretation RF: Relation relation_forward .
interpretation RR: Relation relation_reverse .

interpretation OFL: OrderedSA_Operations relation_forward join_left .
interpretation ORR: OrderedSA_Operations relation_reverse join_right .

lemma distinct_relation_instances:
  "RF.upwards_closed_Kdenote {True} \<and>
    \<not> RR.upwards_closed_Kdenote {True}"
  by (auto simp: Relation.upwards_closed_Kdenote_def
      relation_forward_def relation_reverse_def)

lemma distinct_ordered_sa_operation_instances:
  "OFL.increasing True \<and> \<not> ORR.increasing True"
  by (auto simp: OrderedSA_Operations.increasing_def
      relation_forward_def relation_reverse_def join_left_def join_right_def)

lemma distinct_ordered_sa_residue_instances:
  "\<not> OFL.residue True False \<and> ORR.residue True False"
  by (auto simp: OrderedSA_Operations.residue_def
      relation_forward_def relation_reverse_def join_left_def join_right_def)

lemma increasing_prime_keeps_reachability_layer:
  "OFL.increasing' m \<longleftrightarrow>
    (\<forall>n. relation_forward m n \<longrightarrow> OFL.increasing n)"
  by (simp add: OrderedSA_Operations.increasing'_def)

context Join
begin

lemma implicit_shallow_constructors:
  "Model_sepconL = Join2Sepcon"
  "Model_wandL = Join2Wand"
  "Pred_sepconL = Model_sepconL"
  "Pred_wandL = Model_wandL"
  by (simp_all add: Model_sepconL_def Join2Sepcon_def Model_wandL_def
      Join2Wand_def Pred_sepconL_def Pred_wandL_def)

lemma implicit_function_join:
  "fun_Join f g h \<longleftrightarrow> (\<forall>x. join (f x) (g x) (h x))"
  by (simp add: fun_Join_def)

lemma implicit_option_join:
  "option_Join (Some a) (Some b) (Some c) \<longleftrightarrow> join a b c"
  by (simp add: option_Join_def)

end

context Unit
begin

lemma implicit_units:
  "Pred_empL = Unit2Emp"
  "fun_Unit f \<longleftrightarrow> (\<forall>x. is_unit (f x))"
  by (simp_all add: Pred_empL_def Unit2Emp_def fun_Unit_def)

end

context Pair_Join_Operations
begin

lemma heterogeneous_product_join:
  "prod_Join (a,b) (c,d) (e,f) \<longleftrightarrow> joinA a c e \<and> joinB b d f"
  by (simp add: prod_Join_def)

end

lemma distinct_shallow_join_instances:
  "Join.Pred_sepconL (\<lambda>_ _ _::bool. False) UNIV UNIV = {}"
  "Join.Pred_sepconL (\<lambda>_ _ _::bool. True) UNIV UNIV = UNIV"
  by (auto simp: Join.Pred_sepconL_def WeakSemantics_sepcon_def)

ML \<open>
  val _ = List.app (fn th =>
    if Thm.nprems_of th = 0 then ()
    else error "implicit instance constructor unexpectedly requires laws")
    [@{thm Join.Model_sepconL_def}, @{thm Join.Join2Sepcon_def},
     @{thm Join.Model_wandL_def}, @{thm Join.Join2Wand_def}, @{thm Join.sepconL_def},
     @{thm Join.Pred_sepconL_def}, @{thm Join.Pred_wandL_def},
     @{thm Unit.Unit2Emp_def}, @{thm Unit.Pred_empL_def},
     @{thm Join.option_Join_def}, @{thm Join.fun_Join_def}, @{thm Unit.fun_Unit_def},
     @{thm Pair_Join_Operations.sum_Join_def}, @{thm Pair_Join_Operations.prod_Join_def},
     @{thm Pair_Unit_Operations.prod_Unit_def}]
\<close>

end
