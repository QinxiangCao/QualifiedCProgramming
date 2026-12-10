theory MinimumKripke
  imports
    "../../GeneralLogic/Semantics/Kripke"
    "../Syntax"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/Semantics/Kripke.v
  Rocq SHA-256: 890D73B2F71778669C27149EC6BFE12378E4B97DB327A84E83CB55B8328F1642
  Lean: Lean/unifysl/Unifysl/MinimumLogic/Semantics/Kripke.lean
  Lean SHA-256: C4196D6DDE371951D190BE38AFBB2B88B5D63306EF3009EBF597CA5B77E34067
\<close>

definition kripke_impp ::
  "'w Relation \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_impp R X Y = {m. \<forall>n. R m n \<longrightarrow> n \<in> X \<longrightarrow> n \<in> Y}"

definition kripke_impp_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_impp_on W R X Y =
    {m \<in> W. \<forall>n \<in> W. R m n \<longrightarrow> n \<in> X \<longrightarrow> n \<in> Y}"

lemma kripke_impp_on_UNIV[simp]:
  "kripke_impp_on UNIV R X Y = kripke_impp R X Y"
  unfolding kripke_impp_on_def kripke_impp_def by auto

lemma kripke_impp_on_rel_cong:
  assumes "\<And>x y. x \<in> W \<Longrightarrow> y \<in> W \<Longrightarrow> R x y \<longleftrightarrow> S x y"
  shows "kripke_impp_on W R X Y = kripke_impp_on W S X Y"
  using assms unfolding kripke_impp_on_def by auto

text \<open>
  Rocq declares this operation as @{text "Semantics.impp"}.  The additional
  carrier is the explicit soft-type representation of Rocq's @{text worlds}
  type; values outside it are deliberately unobservable.  These law-free
  locales combine the source module names with a selectable Relation instance.
  They are distinct from the @{text Base.Semantics} denotation interface;
  cross-theory references use their full names to avoid short-name ambiguity.
  @{const kripke_impp_on} is the carrier-relative implementation support.
\<close>

locale Semantics = Relation R
  for R :: "'w Relation"
begin

definition impp ::
  "'w soft_type \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "impp W X Y = kripke_impp_on W R X Y"

lemma impp_closed:
  assumes preorder: "reflp R \<and> transp R"
    and X: "upwards_closed_Kdenote X"
    and Y: "upwards_closed_Kdenote Y"
  shows "upwards_closed_Kdenote (impp UNIV X Y)"
  using assms unfolding Relation.upwards_closed_Kdenote_def impp_def
    kripke_impp_on_def transp_def by (auto; blast)

lemma impp_closed_on:
  assumes preorder: "reflp_on W R \<and> transp_on W R"
    and X: "upwards_closed_Kdenote_on W R X"
    and Y: "upwards_closed_Kdenote_on W R Y"
  shows "upwards_closed_Kdenote_on W R (impp W X Y)"
  using assms
  unfolding upwards_closed_Kdenote_on_def impp_def kripke_impp_on_def rel_on_def
    transp_on_def
  by blast

end

locale SemanticsMono = Relation R
  for R :: "'w Relation"
begin

definition impp ::
  "'w soft_type \<Rightarrow>
    'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble" where
  "impp W X Y = MinimumKripke.Semantics.impp R W X Y"

end

lemma SemanticsMono_impp_valid:
  assumes preorder: "reflp_on W R \<and> transp_on W R"
    and X: "valid_MonoEnsemble W R X"
    and Y: "valid_MonoEnsemble W R Y"
  shows "valid_MonoEnsemble W R (MinimumKripke.SemanticsMono.impp R W X Y)"
  using MinimumKripke.Semantics.impp_closed_on[OF preorder] X Y
  unfolding valid_MonoEnsemble_def MinimumKripke.SemanticsMono.impp_def
    MinimumKripke.Semantics.impp_def by blast

locale KripkeMinimumSemantics = MinimumLanguage impp
    + KripkeSemantics Kworlds build_model denotation + Relation R
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and Kworlds :: "('k, 'w) type_family"
    and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and R :: "'w Relation" +
  fixes M :: 'k
  assumes denote_impp:
    "\<And>x y. Kdenotation M (x \<longrightarrow>\<^sub>p y) =
      MinimumKripke.Semantics.impp R (Kworlds M)
        (Kdenotation M x) (Kdenotation M y)"

context KripkeMinimumSemantics
begin

notation R (infix "\<preceq>\<^sub>K" 50)

lemma sat_impp:
  assumes mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (x \<longrightarrow>\<^sub>p y)) \<longleftrightarrow>
    (\<forall>n. (m \<preceq>\<^sub>K n) \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      ((build_model M n) |= x) \<longrightarrow> ((build_model M n) |= y))"
  using denote_impp[of x y] mw
  unfolding Kdenotation_def MinimumKripke.Semantics.impp_def
    kripke_impp_on_def Base.Semantics.satisfies_def by blast

end

end
