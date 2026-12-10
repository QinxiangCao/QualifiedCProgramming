theory SetElementProperties
  imports "./SetElement" "./SetsDomain"
begin

unbundle proper_relation_syntax


context
  fixes se :: "('s, 'res, 'e) PRE_SETS_ELE"
    and incS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and incR :: "'res \<Rightarrow> 'res \<Rightarrow> bool"
begin

definition PRE_SETS_ELE_Properties :: bool where
  "PRE_SETS_ELE_Properties \<longleftrightarrow>
    Proper ((=) \<Rightarrow>\<^sub>r (incS \<Rightarrow>\<^sub>r incR)) (In_aux se)"

context
  assumes properties: PRE_SETS_ELE_Properties
begin

lemma In_aux_mono:
  "Proper ((=) \<Rightarrow>\<^sub>r (incS \<Rightarrow>\<^sub>r incR)) (In_aux se)"
  using properties unfolding PRE_SETS_ELE_Properties_def .

end
end

context
  fixes se :: "('s, 'e) SETS_ELE"
    and incS :: "'s \<Rightarrow> 's \<Rightarrow> bool"
begin

definition SETS_ELE_Properties :: bool where
  "SETS_ELE_Properties \<longleftrightarrow>
    Proper ((=) \<Rightarrow>\<^sub>r (incS \<Rightarrow>\<^sub>r (\<longrightarrow>))) (In se)"

context
  assumes properties: SETS_ELE_Properties
begin

lemma Sets_In_mono:
  "Proper ((=) \<Rightarrow>\<^sub>r (incS \<Rightarrow>\<^sub>r (\<longrightarrow>))) (In se)"
  using properties unfolding SETS_ELE_Properties_def .

end
end

lemma Prop_PRE_SETS_ELE_Properties:
  "PRE_SETS_ELE_Properties (Prop_PRE_SETS_ELE :: ('a \<Rightarrow> 's, 's, 'a) PRE_SETS_ELE)
     (\<lambda>X Y. \<forall>a. inc (X a) (Y a)) inc"
  by (simp add: PRE_SETS_ELE_Properties_def Proper_def respectful_def Prop_PRE_SETS_ELE_def)

lemma lift_PRE_SETS_ELE_Properties:
  assumes "PRE_SETS_ELE_Properties se
    (\<lambda>X Y. incS X Y) (\<lambda>F G. \<forall>a. incR (F a) (G a))"
  shows "PRE_SETS_ELE_Properties (lift_PRE_SETS_ELE se) incS incR"
  using assms
  by (auto simp: PRE_SETS_ELE_Properties_def Proper_def respectful_def lift_PRE_SETS_ELE_def
      SetsEle.PRE_SETS_ELE_Operations.lift_In_aux_def)

lemma Derived_SETS_ELE_Properties:
  assumes "PRE_SETS_ELE_Properties se incS (\<longrightarrow>)"
  shows "SETS_ELE_Properties (Derived_SETS_ELE se) incS"
  using assms
  by (auto simp: PRE_SETS_ELE_Properties_def SETS_ELE_Properties_def Proper_def respectful_def
      Derived_SETS_ELE_def)

context SETS_Properties
begin

lemma Sets_In_congr:
  fixes se :: "('t, 'e) SETS_ELE"
  assumes mono: "SETS_ELE_Properties se included"
  shows "Proper ((=) \<Rightarrow>\<^sub>r (equiv \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) (In se)"
  using mono
  by (auto simp: SETS_ELE_Properties_def Proper_def respectful_def Sets_equiv_Sets_included)

end
unbundle no proper_relation_syntax

end
