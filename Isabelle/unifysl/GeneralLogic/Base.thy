theory Base
  imports
    "../lib/Ensembles_ext"
    "../lib/SoftType"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/Base.v
  Rocq SHA-256: 78D7E4CAF7811BB3542CC848B78C2693B03F1158DEF51800AF525414F0C11B57
  Lean: Lean/unifysl/Unifysl/GeneralLogic/Base.lean
  Lean SHA-256: F60D4023C8BBB229E874E3E5453632DB7F10B916008A871A88D75F2CAA8BF095

  Language and Model are associated-type records in Rocq.  Isabelle/HOL
  carries their expr/model fields as theory type parameters.  The dependent
  Kworlds family is represented by one world type plus a carrier set for each
  Kripke model; KripkeModelClass explicitly enforces membership in that set.
  See Isabelle/docs/NONTRIVIAL_ADJUSTMENTS.md.
\<close>

type_synonym 'e expr = 'e
type_synonym 'e logic_context = "'e set"

definition empty_context :: "'e logic_context" where
  "empty_context = {}"

locale Provable =
  fixes provable :: "'e expr \<Rightarrow> bool"
begin
  notation provable ("\<turnstile>\<^sub>p _" [40] 40)
end

locale Derivable =
  fixes derivable :: "'e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool"
begin
  notation derivable (infix "|---" 40)
end

locale Derivable1 =
  fixes derivable1 :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
begin
  notation derivable1 (infix "|--" 40)
end

locale LogicEquiv =
  fixes logic_equiv :: "'e expr \<Rightarrow> 'e expr \<Rightarrow> bool"
begin
  notation logic_equiv (infix "--||--" 39)
end

type_synonym 'm model = 'm

locale Semantics =
  fixes denotation :: "'e expr \<Rightarrow> 'm model \<Rightarrow> bool"
begin

definition satisfies :: "'m model \<Rightarrow> 'e expr \<Rightarrow> bool" where
  "satisfies m x \<longleftrightarrow> denotation x m"

notation satisfies (infix "|=" 40)

end

type_synonym 'm ModelClass = "'m model \<Rightarrow> bool"

locale KripkeModel =
  fixes Kworlds :: "('k, 'w) type_family"
    and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm model"

locale KripkeSemantics =
  KripkeModel Kworlds build_model + Semantics denotation
  for Kworlds :: "('k, 'w) type_family"
    and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
begin

definition Kdenotation :: "'k \<Rightarrow> 'e \<Rightarrow> 'w set" where
  "Kdenotation M x = {w \<in> Kworlds M. denotation x (build_model M w)}"

lemma Kdenotation_typed:
  "Kdenotation M x \<subseteq> Kworlds M"
  unfolding KripkeSemantics.Kdenotation_def by blast

end

lemma Kdenotation_cong_on:
  assumes agree:
    "\<And>w. w \<in> Kworlds M \<Longrightarrow>
      denotation x (build_model M w) = denotation' x (build_model' M w)"
  shows "KripkeSemantics.Kdenotation Kworlds build_model denotation M x =
    KripkeSemantics.Kdenotation Kworlds build_model' denotation' M x"
  using agree unfolding KripkeSemantics.Kdenotation_def by auto

type_synonym unit_MD = unit

definition unit_Kworlds :: "(unit, 'm) type_family" where
  "unit_Kworlds _ = UNIV"

definition unit_kMD :: "unit \<Rightarrow> 'm \<Rightarrow> 'm" where
  "unit_kMD _ m = m"

definition AllModel :: "'m ModelClass" where
  "AllModel _ \<longleftrightarrow> True"

context KripkeModel
begin

inductive KripkeModelClass :: "('k \<Rightarrow> bool) \<Rightarrow> 'm ModelClass" where
  Build_KripkeModelClass:
    "w \<in> Kworlds M \<Longrightarrow> H M \<Longrightarrow>
      KripkeModelClass H (build_model M w)"

end

context Derivable
begin
notation derivable (infix "|---" 40)


definition consistent :: "'e logic_context \<Rightarrow> bool" where
  "consistent \<Phi> \<longleftrightarrow> (\<exists>x. \<not> (\<Phi> |--- x))"

end


context Semantics
begin

definition satisfiable :: "'m ModelClass \<Rightarrow> 'e logic_context \<Rightarrow> bool" where
  "satisfiable MC \<Phi> \<longleftrightarrow>
    (\<exists>m. MC m \<and> (\<forall>x. x \<in> \<Phi> \<longrightarrow> (m |= x)))"

definition consequence ::
  "'m ModelClass \<Rightarrow> 'e logic_context \<Rightarrow> 'e \<Rightarrow> bool" where
  "consequence MC \<Phi> y \<longleftrightarrow>
    (\<forall>m. MC m \<longrightarrow> (\<forall>x. x \<in> \<Phi> \<longrightarrow> (m |= x)) \<longrightarrow>
      (m |= y))"

definition valid :: "'m ModelClass \<Rightarrow> 'e \<Rightarrow> bool" where
  "valid MC x \<longleftrightarrow> (\<forall>m. MC m \<longrightarrow> (m |= x))"

end

definition provable_sound ::
  "('e expr \<Rightarrow> bool) \<Rightarrow> ('e expr \<Rightarrow> 'm model \<Rightarrow> bool) \<Rightarrow>
    'm ModelClass \<Rightarrow> bool" where
  "provable_sound provable denotation MC \<longleftrightarrow>
    (\<forall>x. provable x \<longrightarrow> Semantics.valid denotation MC x)"

definition derivable_sound ::
  "('e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool) \<Rightarrow>
    ('e expr \<Rightarrow> 'm model \<Rightarrow> bool) \<Rightarrow> 'm ModelClass \<Rightarrow> bool" where
  "derivable_sound derivable denotation MC \<longleftrightarrow>
    (\<forall>\<Phi> x. derivable \<Phi> x \<longrightarrow> Semantics.consequence denotation MC \<Phi> x)"

definition weakly_complete ::
  "('e expr \<Rightarrow> bool) \<Rightarrow> ('e expr \<Rightarrow> 'm model \<Rightarrow> bool) \<Rightarrow>
    'm ModelClass \<Rightarrow> bool" where
  "weakly_complete provable denotation MC \<longleftrightarrow>
    (\<forall>x. Semantics.valid denotation MC x \<longrightarrow> provable x)"

definition strongly_complete ::
  "('e logic_context \<Rightarrow> 'e expr \<Rightarrow> bool) \<Rightarrow>
    ('e expr \<Rightarrow> 'm model \<Rightarrow> bool) \<Rightarrow> 'm ModelClass \<Rightarrow> bool" where
  "strongly_complete derivable denotation MC \<longleftrightarrow>
    (\<forall>\<Phi> x. Semantics.consequence denotation MC \<Phi> x \<longrightarrow> derivable \<Phi> x)"

locale KripkeModelClass
begin

definition kripke_model_class_join ::
  "('k \<Rightarrow> bool) \<Rightarrow> ('k \<Rightarrow> bool) \<Rightarrow> 'k \<Rightarrow> bool" where
  "kripke_model_class_join X Y M \<longleftrightarrow> X M \<and> Y M"

end

end
