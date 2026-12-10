theory ModelConstrEX
  imports
    "./ProofTheory"
    "../GeneralLogic/ShallowEmbedded/ModelLanguage"
begin

text \<open>
  Rocq: Rocq/unifysl/ShallowQuantifierLogic/ModelConstrEX.v
  Rocq SHA-256: F809A68C02D342A5CBFA7A3982609DF2CFF1A7BDCB796F5B5EF2A0E178E8509F
  Lean: Lean/unifysl/Unifysl/ShallowQuantifierLogic/ModelConstrEX.lean
  Lean SHA-256: 3F6F719B0DAABAFFE5D8FF3601FCA2E7105999F81DEE9E5F1D4AD488DD7252A0
\<close>

locale ExpDefinition_Model =
  ShallowExistsLanguage exp
  for exp :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" +
  assumes model2exp: "\<And>x. exp x = {m. \<exists>a. m \<in> x a}"

definition Model2Exp :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" where
  "Model2Exp x = {m. \<exists>a. m \<in> x a}"

lemma Model2Exp_Normal:
  "ExpDefinition_Model (Model2Exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by standard (simp add: Model2Exp_def)

definition expL :: "('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L" where
  "expL = Model2Exp"

lemma expL_unfold:
  "expL = (Model2Exp :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)"
  by (simp add: expL_def)

definition Model2Derivable1 :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool" where
  "Model2Derivable1 x y \<longleftrightarrow> (\<forall>m. m \<in> x \<longrightarrow> m \<in> y)"

lemma Model2Derivable1_shared:
  "Model2Derivable1 =
    (ModelLanguage.Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
  by (rule ext)+
    (simp add: Model2Derivable1_def ModelLanguage.Model2Derivable1_def)

lemma Model2ExpDeduction:
  "ShallowExistsDeduction
    (expL :: ('a \<Rightarrow> 'm Model_L) \<Rightarrow> 'm Model_L)
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  fix P Q x
  assume h: "Model2Derivable1 P (Q x)"
  show "Model2Derivable1 P (expL Q)"
    using h unfolding Model2Derivable1_def expL_def Model2Exp_def by blast
next
  fix P Q
  assume h: "\<And>x. Model2Derivable1 (P x) Q"
  show "Model2Derivable1 (expL P) Q"
    using h unfolding Model2Derivable1_def expL_def Model2Exp_def by blast
qed

end
