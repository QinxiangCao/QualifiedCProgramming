theory Instance_Registration_Test imports "Unifysl.Interface"
begin

lemma bool_predicate_instance:
  "TrivialMinimumSemantics
    (Pred_minL :: bool Pred_L \<Rightarrow> bool Pred_L \<Rightarrow> bool Pred_L) Pred_SM"
  by unfold_locales

lemma nat_predicate_instance:
  "TrivialMinimumSemantics
    (Pred_minL :: nat Pred_L \<Rightarrow> nat Pred_L \<Rightarrow> nat Pred_L) Pred_SM"
  by unfold_locales

lemma arbitrary_join_instance:
  fixes J :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  shows "SepconSemantics (Join.Pred_sepconL J) J unit_Kworlds unit_kMD () Pred_SM"
  by unfold_locales

lemma identity_relation_instance:
  "IdentityKripkeIntuitionisticModel ((=) :: int \<Rightarrow> int \<Rightarrow> bool)"
  by unfold_locales

context LogicTheoremSig'
begin
lemma deduction_output_registered: "BasicDeduction derivable1"
  by unfold_locales
lemma axiomatization_output_registered: "MinimumAxiomatization impp provable"
  by unfold_locales
end

ML \<open>
val facts=[@{thm bool_predicate_instance}, @{thm nat_predicate_instance},
  @{thm arbitrary_join_instance}, @{thm identity_relation_instance},
  @{thm LogicTheoremSig'.deduction_output_registered},
  @{thm LogicTheoremSig'.axiomatization_output_registered}];
val _=if null(Thm_Deps.all_oracles facts) then () else error "Instance registration oracle";
\<close>
end
