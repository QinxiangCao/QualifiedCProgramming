theory ModelLanguageMetaLogic
  imports
    "../../PropositionalLogic/ShallowEmbedded/ModelLanguagePropositionalLogic"
    "../ProofTheory/ProofRules"
begin

text \<open>
  Rocq: Rocq/unifysl/MetaLogicInj/ShallowEmbedded/ModelLanguageMetaLogic.v
  Rocq SHA-256: B898A71F210D67ED94F4C8ADB27AFD2BD23F3BD435E46EDA2FECF1F056518922
  Lean: Lean/unifysl/Unifysl/MetaLogicInj/ShallowEmbedded/ModelLanguageMetaLogic.lean
  Lean SHA-256: 04AD22FDE76F13C78EA3863613C0CD7A3EFA13DBA944B3AE401B6CC81B01B374
\<close>

definition Model2CoqProp :: "bool \<Rightarrow> 'm Model_L" where
  "Model2CoqProp P = {m. P}"

locale CoqPropDefinition_Model =
  CoqPropLanguage coq_prop
  for coq_prop :: "bool \<Rightarrow> 'm Model_L" +
  assumes model2coqprop: "\<And>P m. (m \<in> \<lceil>P\<rceil>\<^sub>p) = P"

lemma Model2CoqProp_Normal:
  "CoqPropDefinition_Model (Model2CoqProp :: bool \<Rightarrow> 'm Model_L)"
  by (unfold_locales, simp add: Model2CoqProp_def)

lemma Model2CoqPropDeduction:
  "CoqPropDeduction Model2Truep Model2CoqProp
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  show "\<And>P x. P \<Longrightarrow> Model2Derivable1 x (Model2CoqProp P)"
    unfolding Model2Derivable1_def Model2CoqProp_def by blast
  show "\<And>P x. (P \<Longrightarrow> Model2Derivable1 Model2Truep x) \<Longrightarrow>
      Model2Derivable1 (Model2CoqProp P) x"
    unfolding Model2Derivable1_def Model2CoqProp_def Model2Truep_def by blast
qed

end
