theory Source_Fidelity_Test
  imports
    Unifysl.Interface
    Unifysl.OSAGenerators
begin

lemma expL_is_source_transparent:
  "ModelConstrEX.expL =
    (ModelConstrEX.Model2Exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by (rule ModelConstrEX.expL_unfold)

lemma allL_is_source_transparent:
  "ModelConstrALL.allL =
    (ModelConstrALL.Model2All :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by (rule ModelConstrALL.allL_unfold)

lemma model2derivable1_instances_match_shared:
  "(ModelConstrEX.Model2Derivable1 ::
      'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool) =
      ModelLanguage.Model2Derivable1"
  "(ModelConstrALL.Model2Derivable1 ::
      'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool) =
      ModelLanguage.Model2Derivable1"
  by (rule ModelConstrEX.Model2Derivable1_shared,
      rule ModelConstrALL.Model2Derivable1_shared)

lemma option_and_sum_join_are_source_transparent:
  "Join.option_Join join = Join.option_join join"
  "Pair_Join_Operations.sum_Join joinA joinB = Pair_Join_Operations.sum_join joinA joinB"
  by (rule option_Join_unfold, rule sum_Join_unfold)

lemma option01_and_option00_instances_are_distinct:
  "option01_relation (=) None (Some ())"
  "\<not> option00_relation (=) None (Some ())"
  by (rule option01_relation.None_Some_option01,
      auto elim: option00_relation.cases)

context LogicTheoremSig'
begin

lemma demo932_term_instances_are_source_transparent:
  "J = join"
  "U = is_unit"
  "sepconL = sepcon"
  "wandL = wand"
  "orpL = orp"
  "andpL = andp"
  "minL = impp"
  "expL = exp"
  "allpL = allp"
  "empL = emp"
  "coq_prop_L = coq_prop"
  "truepL = truep"
  "iter_sepcon_L = iter_sepcon"
  "iffpL = iffp"
  "GammaD1 = derivable1"
  "GammaP = provable"
  "GammaE = logic_equiv"
  by (simp_all add: demo932_instance_unfolds)

end

end
