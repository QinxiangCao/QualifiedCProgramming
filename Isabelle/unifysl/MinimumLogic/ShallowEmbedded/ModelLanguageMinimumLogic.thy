theory ModelLanguageMinimumLogic
  imports
    "../../GeneralLogic/ShallowEmbedded/ModelLanguage"
    "../Semantics/SemanticEquiv"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/ShallowEmbedded/ModelLanguageMinimumLogic.v
  Rocq SHA-256: 722F9593C1A2A1A6A5D451044235BCBD3266AA7D1FBA714457D96B5C7A571AE7
  Lean: Lean/unifysl/Unifysl/MinimumLogic/ShallowEmbedded/ModelLanguageMinimumLogic.lean
  Lean SHA-256: 1A412D4C327E31F696CF41043C66E73941705C0646DC9D129F242D6DD64A270C
\<close>

definition Model2Impp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" where
  "Model2Impp x y = {m. m \<in> x \<longrightarrow> m \<in> y}"

locale ImppDefinition_Model =
  MinimumLanguage impp
  for impp :: "'m Model_L \<Rightarrow> 'm Model_L \<Rightarrow> 'm Model_L" +
  assumes model2impp: "\<And>x y. (x \<longrightarrow>\<^sub>p y) = {m. m \<in> x \<longrightarrow> m \<in> y}"

lemma Model2Impp_Normal: "ImppDefinition_Model Model2Impp"
  unfolding Model2Impp_def by unfold_locales simp

lemma kminSM:
  "KripkeMinimumSemantics Model2Impp unit_Kworlds unit_kMD SM (=) ()"
proof (rule Trivial2Kripke)
  show "TrivialMinimumSemantics Model2Impp SM"
  proof
    fix x y
    show "{m. SM (Model2Impp x y) m} =
      Trivial.Semantics.impp {m. SM x m} {m. SM y m}"
      unfolding Model2Impp_def SM_def Trivial.Semantics.impp_def by auto
  qed
qed


interpretation kminSM: KripkeMinimumSemantics "Model2Impp" "unit_Kworlds" "unit_kMD" "SM" "(=)" "()"
  by (rule kminSM)





end
