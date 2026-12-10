theory ModelLanguagePropositionalLogic
  imports
    "../../MinimumLogic/ShallowEmbedded/ModelLanguageMinimumLogic"
    "../ProofTheory/Classical"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/ShallowEmbedded/ModelLanguagePropositionalLogic.v
  Rocq SHA-256: C946511DFD32E3D2E0B5DF86D733DFC0CAA8AC7061DCF303B0E5B3C1867B8C4C
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/ShallowEmbedded/ModelLanguagePropositionalLogic.lean
  Lean SHA-256: 5398AA9F801DC09770730589ECD14AAFC9FC3D746E2B86FD82F6C7F191F0458F

  This is the first fixed predicate model in the propositional layer.  The
  abstract proof-theory files above do not depend on these definitions.
\<close>

definition Model2Iffp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "Model2Iffp x y = {m. (m \<in> x) = (m \<in> y)}"

locale IffpDefinition_Model =
  IffLanguage iffp
  for iffp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" +
  assumes model2iffp: "\<And>x y. (x <--> y) = {m. (m \<in> x) = (m \<in> y)}"

lemma Model2Iffp_Normal: "IffpDefinition_Model (Model2Iffp ::
    'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L)"
  by (unfold_locales, simp add: Model2Iffp_def)

definition Model2Andp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "Model2Andp x y = {m. m \<in> x \<and> m \<in> y}"

locale AndpDefinition_Model =
  AndLanguage andp
  for andp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" +
  assumes model2andp: "\<And>x y. (x && y) = {m. m \<in> x \<and> m \<in> y}"

lemma Model2Andp_Normal: "AndpDefinition_Model (Model2Andp ::
    'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L)"
  by (unfold_locales, simp add: Model2Andp_def)

definition Model2Orp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "Model2Orp x y = {m. m \<in> x \<or> m \<in> y}"

locale OrpDefinition_Model =
  OrLanguage orp
  for orp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" +
  assumes model2orp: "\<And>x y. (x || y) = {m. m \<in> x \<or> m \<in> y}"

lemma Model2Orp_Normal: "OrpDefinition_Model (Model2Orp ::
    'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L)"
  by (unfold_locales, simp add: Model2Orp_def)

definition Model2Truep :: "'m Model_L" where
  "Model2Truep = UNIV"

locale TrueDefinition_Model =
  TrueLanguage truep
  for truep :: "'m Model_L" +
  assumes model2truep: "\<And>m. (m \<in> TT) = True"

lemma Model2Truep_Normal: "TrueDefinition_Model (Model2Truep :: 'm Model_L)"
  by (unfold_locales, simp add: Model2Truep_def)

lemma Model2ImpAdjoint:
  "ImpAndAdjointDeduction Model2Impp Model2Andp
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
  unfolding ImpAndAdjointDeduction_def Model2Impp_def Model2Andp_def
    Model2Derivable1_def by blast

lemma Model2MinD1:
  "MinimumDeduction Model2Impp
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  show "\<And>x y z. Model2Derivable1 x (Model2Impp y z) \<Longrightarrow>
      Model2Derivable1 x y \<Longrightarrow> Model2Derivable1 x z"
    unfolding Model2Derivable1_def Model2Impp_def by blast
  show "\<And>x y z. Model2Derivable1 (Model2Impp x y) z \<Longrightarrow>
      Model2Derivable1 x (Model2Impp y z)"
    unfolding Model2Derivable1_def Model2Impp_def by blast
  show "\<And>x y. Model2Derivable1 x (Model2Impp y y)"
    unfolding Model2Derivable1_def Model2Impp_def by blast
  show "\<And>x y. Model2Derivable1 x (Model2Impp y x)"
    unfolding Model2Derivable1_def Model2Impp_def by blast
  show "\<And>x y z. Model2Derivable1 (Model2Impp x (Model2Impp y z))
      (Model2Impp (Model2Impp x y) (Model2Impp x z))"
    unfolding Model2Derivable1_def Model2Impp_def by blast
qed

lemma Model2AndDeduction:
  "AndDeduction Model2Andp
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  show "\<And>x y z. Model2Derivable1 x y \<Longrightarrow> Model2Derivable1 x z \<Longrightarrow>
      Model2Derivable1 x (Model2Andp y z)"
    unfolding Model2Derivable1_def Model2Andp_def by blast
  show "\<And>x y. Model2Derivable1 (Model2Andp x y) x"
    unfolding Model2Derivable1_def Model2Andp_def by blast
  show "\<And>x y. Model2Derivable1 (Model2Andp x y) y"
    unfolding Model2Derivable1_def Model2Andp_def by blast
qed

lemma Model2OrDeduction:
  "OrDeduction Model2Orp
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  show "\<And>x y. Model2Derivable1 x (Model2Orp x y)"
    unfolding Model2Derivable1_def Model2Orp_def by blast
  show "\<And>x y. Model2Derivable1 y (Model2Orp x y)"
    unfolding Model2Derivable1_def Model2Orp_def by blast
  show "\<And>x y z. Model2Derivable1 x z \<Longrightarrow> Model2Derivable1 y z \<Longrightarrow>
      Model2Derivable1 (Model2Orp x y) z"
    unfolding Model2Derivable1_def Model2Orp_def by blast
qed

lemma Model2IffDeduction:
  "IffDeduction Model2Impp Model2Iffp
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
proof
  show "\<And>x y. Model2Derivable1 (Model2Impp x y)
      (Model2Impp (Model2Impp y x) (Model2Iffp x y))"
    unfolding Model2Derivable1_def Model2Impp_def Model2Iffp_def by blast
  show "\<And>x y. Model2Derivable1 (Model2Iffp x y) (Model2Impp x y)"
    unfolding Model2Derivable1_def Model2Impp_def Model2Iffp_def by blast
  show "\<And>x y. Model2Derivable1 (Model2Iffp x y) (Model2Impp y x)"
    unfolding Model2Derivable1_def Model2Impp_def Model2Iffp_def by blast
qed

lemma Model2TrueDeduction:
  "TrueDeduction Model2Truep
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
  unfolding TrueDeduction_def Model2Truep_def Model2Derivable1_def by blast

lemma Model2BasicDeduction:
  "BasicDeduction (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
  unfolding BasicDeduction_def Model2Derivable1_def by blast

lemma Model2MinumumDeduction':
  "MinimumDeduction Model2Impp
    (Model2Derivable1 :: 'm Model_L \<Rightarrow> 'm Model_L \<Rightarrow> bool)"
  by (rule Model2MinD1)

end
