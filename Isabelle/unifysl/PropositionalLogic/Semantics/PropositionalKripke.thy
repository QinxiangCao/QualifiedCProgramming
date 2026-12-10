theory PropositionalKripke
  imports
    "../../MinimumLogic/Semantics/MinimumKripke"
    "../PropositionalSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/Semantics/Kripke.v
  Rocq SHA-256: 8676B9CBBB927E73FE29A6ABEB9B78AE91E1D8F775A7B7146789C152FFE6FC95
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/Semantics/Kripke.lean
  Lean SHA-256: 32C4CFEAEE01CE2EEFD5F332886ED09AD78C963BBC4158586DED42AA228EC1CE

  The source basename Kripke collides with GeneralLogic/Semantics/Kripke in
  PredicatePropositionalLogic's context.  Only the Isabelle theory basename
  is qualified.  The @{text "kripke_*"} prefix remains the internal API that
  distinguishes this implementation from Trivial semantics; transparent
  definitions in the assumption-free @{text Semantics} locale preserve the Rocq module names.
  The relation remains an explicit argument throughout; it is never
  identified with HOL equality.
\<close>

definition kripke_andp :: "'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_andp X Y = {m. m \<in> X \<and> m \<in> Y}"

definition kripke_orp :: "'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_orp X Y = {m. m \<in> X \<or> m \<in> Y}"

definition kripke_falsep :: "'w set" where
  "kripke_falsep = {}"

definition kripke_truep :: "'w set" where
  "kripke_truep = UNIV"

definition kripke_iffp ::
  "'w Relation \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_iffp R X Y = kripke_andp (kripke_impp R X Y) (kripke_impp R Y X)"

definition kripke_negp :: "'w Relation \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_negp R X = kripke_impp R X kripke_falsep"

definition kripke_andp_on ::
  "'w soft_type \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_andp_on W X Y = W \<inter> kripke_andp X Y"

definition kripke_orp_on ::
  "'w soft_type \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_orp_on W X Y = W \<inter> kripke_orp X Y"

definition kripke_falsep_on :: "'w soft_type \<Rightarrow> 'w set" where
  "kripke_falsep_on W = W \<inter> kripke_falsep"

definition kripke_truep_on :: "'w soft_type \<Rightarrow> 'w set" where
  "kripke_truep_on W = W"

definition kripke_iffp_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_iffp_on W R X Y =
    kripke_andp_on W (kripke_impp_on W R X Y) (kripke_impp_on W R Y X)"

definition kripke_negp_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "kripke_negp_on W R X = kripke_impp_on W R X (kripke_falsep_on W)"

text \<open>
  Rocq places the following six operations in its @{text Semantics} module.
  The locale is a module container with no additional parameters or laws.
  Their explicit carrier is the soft-type image of Rocq's worlds type.  The
  established @{text "kripke_*_on"} constants remain available and are the
  implementation behind these transparent source-name aliases.
\<close>

locale Semantics
begin

definition andp ::
  "'w soft_type \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "andp W X Y = kripke_andp_on W X Y"

definition orp ::
  "'w soft_type \<Rightarrow> 'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "orp W X Y = kripke_orp_on W X Y"

definition falsep :: "'w soft_type \<Rightarrow> 'w set" where
  "falsep W = kripke_falsep_on W"

definition truep :: "'w soft_type \<Rightarrow> 'w set" where
  "truep W = kripke_truep_on W"

definition iffp ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow>
    'w set \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "iffp W R X Y = kripke_iffp_on W R X Y"

definition negp ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow> 'w set \<Rightarrow> 'w set" where
  "negp W R X = kripke_negp_on W R X"

end

lemma kripke_andp_on_UNIV[simp]:
  "kripke_andp_on UNIV X Y = kripke_andp X Y"
  unfolding kripke_andp_on_def by simp

lemma kripke_orp_on_UNIV[simp]:
  "kripke_orp_on UNIV X Y = kripke_orp X Y"
  unfolding kripke_orp_on_def by simp

lemma kripke_falsep_on_UNIV[simp]:
  "kripke_falsep_on UNIV = (kripke_falsep :: 'w set)"
  unfolding kripke_falsep_on_def by simp

lemma kripke_truep_on_UNIV[simp]:
  "kripke_truep_on UNIV = (kripke_truep :: 'w set)"
  unfolding kripke_truep_on_def kripke_truep_def by simp

lemma kripke_iffp_on_UNIV[simp]:
  "kripke_iffp_on UNIV R X Y = kripke_iffp R X Y"
  unfolding kripke_iffp_on_def kripke_iffp_def by simp

lemma kripke_negp_on_UNIV[simp]:
  "kripke_negp_on UNIV R X = kripke_negp R X"
  unfolding kripke_negp_on_def kripke_negp_def by simp

lemma kripke_iffp_on_rel_cong:
  assumes "\<And>x y. x \<in> W \<Longrightarrow> y \<in> W \<Longrightarrow> R x y \<longleftrightarrow> S x y"
  shows "kripke_iffp_on W R X Y = kripke_iffp_on W S X Y"
proof -
  have forward:
    "kripke_impp_on W R X Y = kripke_impp_on W S X Y"
    by (rule kripke_impp_on_rel_cong[OF assms])
  have backward:
    "kripke_impp_on W R Y X = kripke_impp_on W S Y X"
    by (rule kripke_impp_on_rel_cong[OF assms])
  show ?thesis
    unfolding kripke_iffp_on_def by (simp only: forward backward)
qed

lemma kripke_negp_on_rel_cong:
  assumes "\<And>x y. x \<in> W \<Longrightarrow> y \<in> W \<Longrightarrow> R x y \<longleftrightarrow> S x y"
  shows "kripke_negp_on W R X = kripke_negp_on W S X"
proof -
  have implication:
    "kripke_impp_on W R X (kripke_falsep_on W) =
      kripke_impp_on W S X (kripke_falsep_on W)"
    by (rule kripke_impp_on_rel_cong[OF assms])
  show ?thesis
    unfolding kripke_negp_on_def by (rule implication)
qed

context Relation
begin

lemma andp_closed:
  assumes X: "upwards_closed_Kdenote X"
    and Y: "upwards_closed_Kdenote Y"
  shows "upwards_closed_Kdenote (kripke_andp X Y)"
  using X Y unfolding upwards_closed_Kdenote_def kripke_andp_def by blast

lemma orp_closed:
  assumes X: "upwards_closed_Kdenote X"
    and Y: "upwards_closed_Kdenote Y"
  shows "upwards_closed_Kdenote (kripke_orp X Y)"
  using X Y unfolding upwards_closed_Kdenote_def kripke_orp_def by blast

lemma falsep_closed: "upwards_closed_Kdenote kripke_falsep"
  unfolding upwards_closed_Kdenote_def kripke_falsep_def by blast

lemma truep_closed: "upwards_closed_Kdenote kripke_truep"
  unfolding upwards_closed_Kdenote_def kripke_truep_def by blast

end

lemma andp_closed_on:
  assumes X: "upwards_closed_Kdenote_on W R X"
    and Y: "upwards_closed_Kdenote_on W R Y"
  shows "upwards_closed_Kdenote_on W R (kripke_andp_on W X Y)"
  using X Y
  unfolding upwards_closed_Kdenote_on_def kripke_andp_on_def kripke_andp_def
    rel_on_def
  by blast

lemma orp_closed_on:
  assumes X: "upwards_closed_Kdenote_on W R X"
    and Y: "upwards_closed_Kdenote_on W R Y"
  shows "upwards_closed_Kdenote_on W R (kripke_orp_on W X Y)"
  using X Y
  unfolding upwards_closed_Kdenote_on_def kripke_orp_on_def kripke_orp_def
    rel_on_def
  by blast

lemma falsep_closed_on:
  "upwards_closed_Kdenote_on W R (kripke_falsep_on W)"
  unfolding upwards_closed_Kdenote_on_def kripke_falsep_on_def
    kripke_falsep_def by blast

lemma truep_closed_on:
  "upwards_closed_Kdenote_on W R (kripke_truep_on W)"
  unfolding upwards_closed_Kdenote_on_def kripke_truep_on_def rel_on_def by blast

text \<open>Proof-carrying source values use carrier-relative data and
  the validity theorems below; no second computation is introduced.\<close>

locale SemanticsMono
begin

definition andp ::
  "'w soft_type \<Rightarrow> 'w MonoEnsemble \<Rightarrow>
    'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble" where
  "andp W X Y = kripke_andp_on W X Y"

definition orp ::
  "'w soft_type \<Rightarrow> 'w MonoEnsemble \<Rightarrow>
    'w MonoEnsemble \<Rightarrow> 'w MonoEnsemble" where
  "orp W X Y = kripke_orp_on W X Y"

definition falsep :: "'w soft_type \<Rightarrow> 'w MonoEnsemble" where
  "falsep W = kripke_falsep_on W"

end

lemma SemanticsMono_andp_valid:
  assumes X: "valid_MonoEnsemble W R X"
    and Y: "valid_MonoEnsemble W R Y"
  shows "valid_MonoEnsemble W R (PropositionalKripke.SemanticsMono.andp W X Y)"
  using andp_closed_on[OF X[unfolded valid_MonoEnsemble_def]
      Y[unfolded valid_MonoEnsemble_def]]
  unfolding valid_MonoEnsemble_def PropositionalKripke.SemanticsMono.andp_def .

lemma SemanticsMono_orp_valid:
  assumes X: "valid_MonoEnsemble W R X"
    and Y: "valid_MonoEnsemble W R Y"
  shows "valid_MonoEnsemble W R (PropositionalKripke.SemanticsMono.orp W X Y)"
  using orp_closed_on[OF X[unfolded valid_MonoEnsemble_def]
      Y[unfolded valid_MonoEnsemble_def]]
  unfolding valid_MonoEnsemble_def PropositionalKripke.SemanticsMono.orp_def .

lemma SemanticsMono_falsep_valid:
  "valid_MonoEnsemble W R (PropositionalKripke.SemanticsMono.falsep W)"
  unfolding valid_MonoEnsemble_def PropositionalKripke.SemanticsMono.falsep_def
  by (rule falsep_closed_on)

locale KripkeAndSemantics =
  KripkeSemantics Kworlds build_model denotation + AndLanguage andp
  for andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and Kworlds :: "('k, 'w) type_family" and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_andp:
    "\<And>x y. KripkeSemantics.Kdenotation Kworlds build_model denotation M (x && y) =
      kripke_andp_on (Kworlds M) (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"

locale KripkeOrSemantics =
  KripkeSemantics Kworlds build_model denotation + OrLanguage orp
  for orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and Kworlds :: "('k, 'w) type_family" and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_orp:
    "\<And>x y. KripkeSemantics.Kdenotation Kworlds build_model denotation M (x || y) =
      kripke_orp_on (Kworlds M) (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"

locale KripkeFalseSemantics =
  KripkeSemantics Kworlds build_model denotation + FalseLanguage falsep
  for falsep :: 'e and Kworlds :: "('k, 'w) type_family"
    and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm" and M :: 'k
    and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_falsep:
    "KripkeSemantics.Kdenotation Kworlds build_model denotation M falsep =
      kripke_falsep_on (Kworlds M)"

locale KripkeTrueSemantics =
  KripkeSemantics Kworlds build_model denotation + TrueLanguage truep
  for truep :: 'e and Kworlds :: "('k, 'w) type_family"
    and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm" and M :: 'k
    and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_truep:
    "KripkeSemantics.Kdenotation Kworlds build_model denotation M truep =
      kripke_truep_on (Kworlds M)"

locale KripkeIffSemantics =
  KripkeSemantics Kworlds build_model denotation + Relation R + IffLanguage iffp
  for iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and R :: "'w Relation"
    and Kworlds :: "('k, 'w) type_family" and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_iffp:
    "\<And>x y. KripkeSemantics.Kdenotation Kworlds build_model denotation M (x <--> y) =
      kripke_iffp_on (Kworlds M) R
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"

locale KripkeNegSemantics =
  KripkeSemantics Kworlds build_model denotation + Relation R + NegLanguage negp
  for negp :: "'e \<Rightarrow> 'e" and R :: "'w Relation"
    and Kworlds :: "('k, 'w) type_family" and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_negp:
    "\<And>x. KripkeSemantics.Kdenotation Kworlds build_model denotation M (~~ x) =
      kripke_negp_on (Kworlds M) R
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)"

context KripkeAndSemantics
begin

lemma sat_andp:
  assumes mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (x && y)) \<longleftrightarrow>
    (((build_model M m) |= x) \<and>
      ((build_model M m) |= y))"
  using denote_andp[of x y] mw
  unfolding KripkeSemantics.Kdenotation_def Base.Semantics.satisfies_def kripke_andp_on_def kripke_andp_def
  by blast

end
context KripkeOrSemantics
begin

lemma sat_orp:
  assumes mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (x || y)) \<longleftrightarrow>
    (((build_model M m) |= x) \<or>
      ((build_model M m) |= y))"
  using denote_orp[of x y] mw
  unfolding KripkeSemantics.Kdenotation_def Base.Semantics.satisfies_def kripke_orp_on_def kripke_orp_def
  by blast

end
context KripkeFalseSemantics
begin

lemma sat_falsep:
  assumes mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (FF)) \<longleftrightarrow> False"
  using denote_falsep mw
  unfolding KripkeSemantics.Kdenotation_def Base.Semantics.satisfies_def kripke_falsep_on_def kripke_falsep_def
  by blast

end
context KripkeTrueSemantics
begin

lemma sat_truep:
  assumes mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (TT)) \<longleftrightarrow> True"
  using denote_truep mw
  unfolding KripkeSemantics.Kdenotation_def Base.Semantics.satisfies_def kripke_truep_on_def by blast

end
context KripkeIffSemantics
begin

notation R (infix "\<preceq>\<^sub>K" 50)

lemma sat_iffp:
  assumes mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (x <--> y)) \<longleftrightarrow>
    (\<forall>n. (m \<preceq>\<^sub>K n) \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      (((build_model M n) |= x) \<longleftrightarrow>
       ((build_model M n) |= y)))"
  using denote_iffp[of x y] mw
  unfolding KripkeSemantics.Kdenotation_def Base.Semantics.satisfies_def kripke_iffp_on_def kripke_andp_on_def
    kripke_andp_def kripke_impp_on_def by blast

end
context KripkeNegSemantics
begin

notation R (infix "\<preceq>\<^sub>K" 50)

lemma sat_negp:
  assumes mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (~~ x)) \<longleftrightarrow>
    (\<forall>n. (m \<preceq>\<^sub>K n) \<longrightarrow> n \<in> Kworlds M \<longrightarrow>
      \<not> ((build_model M n) |= x))"
  using denote_negp[of x] mw
  unfolding KripkeSemantics.Kdenotation_def Base.Semantics.satisfies_def kripke_negp_on_def kripke_falsep_on_def
    kripke_falsep_def kripke_impp_on_def by blast

end
context KripkeIffSemantics
begin

lemma valid_iffp:
  assumes refl: "reflp_on (Kworlds M) R"
    and valid: "\<And>m. m \<in> Kworlds M \<Longrightarrow>
      ((build_model M m) |= (x <--> y))"
    and mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= x) \<longleftrightarrow>
    ((build_model M m) |= y)"
  using iffD1[OF sat_iffp[OF mw] valid[OF mw]] refl mw
  unfolding reflp_on_def by blast

end


end
