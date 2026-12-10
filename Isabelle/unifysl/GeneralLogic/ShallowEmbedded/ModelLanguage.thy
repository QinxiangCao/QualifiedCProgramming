theory ModelLanguage
  imports "../KripkeModel"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/ShallowEmbedded/ModelLanguage.v
  Rocq SHA-256: D6DBD354ACCC43C95C7BFF4E8068CC02E76927970101328E0BB5C602D90D10A8
  Lean: Lean/unifysl/Unifysl/GeneralLogic/ShallowEmbedded/ModelLanguage.lean
  Lean SHA-256: 34EEEC47DCE61B3977782644AFA274600A8541BD4857AFDE6D047866CF9EBD2B
\<close>

type_synonym 'm Model_L = "'m set"

definition Model2Provable :: "'m Model_L \<Rightarrow> bool" where
  "Model2Provable x \<longleftrightarrow> (\<forall>m. m \<in> x)"

locale ProvableDefinition_Model =
  Provable GammaP
  for GammaP :: "'m Model_L \<Rightarrow> bool" +
  assumes model2provable: "\<And>x. GammaP x \<longleftrightarrow> (\<forall>m. m \<in> x)"

lemma Model2Provable_Normal:
  "ProvableDefinition_Model (Model2Provable :: 'm Model_L \<Rightarrow> bool)"
  by (unfold_locales, simp add: Model2Provable_def)

definition Model2Derivable1 :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool" where
  "Model2Derivable1 x y \<longleftrightarrow> (\<forall>m. m \<in> x \<longrightarrow> m \<in> y)"

locale Derivable1Definition_Model =
  Derivable1 GammaD1
  for GammaD1 :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool" +
  assumes model2deriable1:
    "\<And>x y. GammaD1 x y \<longleftrightarrow> (\<forall>m. m \<in> x \<longrightarrow> m \<in> y)"

lemma Model2Derivable1_Normal:
  "Derivable1Definition_Model
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
  by (unfold_locales, simp add: Model2Derivable1_def)

definition modelR :: "'m Relation" where
  "modelR = (=)"

definition SM :: "'m Model_L \<Rightarrow> 'm \<Rightarrow> bool" where
  "SM x m \<longleftrightarrow> m \<in> x"

end
