theory ModelConstrALL
  imports
    "./ProofTheory"
    "../GeneralLogic/ShallowEmbedded/ModelLanguage"
begin

text \<open>
  Rocq: Rocq/unifysl/ShallowQuantifierLogic/ModelConstrALL.v
  Rocq SHA-256: 2AFAF97A5718579558C10F128BC1A187DDF3A44CADBF10D760BC2BF63666B150
  Lean: Lean/unifysl/Unifysl/ShallowQuantifierLogic/ModelConstrALL.lean
  Lean SHA-256: 4560D9674123AFAD5AAEB13E07018B8964110D148060C36CB6648392047B95D6
\<close>

locale AllpDefinition_Model =
  ShallowForallLanguage allp
  for allp :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" +
  assumes model2all: "\<And>x. allp x = {m. \<forall>a. m \<in> x a}"

definition Model2All :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" where
  "Model2All x = {m. \<forall>a. m \<in> x a}"

lemma Model2Allp_Normal:
  "AllpDefinition_Model (Model2All :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by standard (simp add: Model2All_def)

definition allL :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" where
  "allL = Model2All"

lemma allL_unfold:
  "allL = (Model2All :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by (simp add: allL_def)

definition Model2Derivable1 :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool" where
  "Model2Derivable1 x y \<longleftrightarrow> (\<forall>m. m \<in> x \<longrightarrow> m \<in> y)"

lemma Model2Derivable1_shared:
  "Model2Derivable1 =
    (ModelLanguage.Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
  by (rule ext)+
    (simp add: Model2Derivable1_def ModelLanguage.Model2Derivable1_def)

lemma Model2AllDeduction:
  "ShallowForallDeduction
    (allL :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  fix P Q
  assume h: "\<And>x. Model2Derivable1 P (Q x)"
  show "Model2Derivable1 P (allL Q)"
    using h unfolding Model2Derivable1_def allL_def Model2All_def by blast
next
  fix P Q x
  assume h: "Model2Derivable1 (P x) Q"
  show "Model2Derivable1 (allL P) Q"
    using h unfolding Model2Derivable1_def allL_def Model2All_def by blast
qed

end
