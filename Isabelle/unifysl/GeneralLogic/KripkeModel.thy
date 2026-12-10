theory KripkeModel
  imports
    "./Base"
    "../lib/RelationPairs_ext"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/KripkeModel.v
  Rocq SHA-256: 2BE757497BB239D4074DB0DD97B84E2AC1CF12243F455C4876526382A6BA9FA8
  Lean: Lean/unifysl/Unifysl/GeneralLogic/KripkeModel.lean
  Lean SHA-256: 65754512E16C43D9AF91E8EE7C0C1C9D6F5258033CBDC1F29A54690DDC8CF11D
\<close>

type_synonym 'w Relation = "'w \<Rightarrow> 'w \<Rightarrow> bool"

locale Relation =
  fixes Krelation :: "'w Relation"
begin

  notation Krelation (infix "\<preceq>\<^sub>K" 50)

definition upwards_closed_Kdenote :: "'w set \<Rightarrow> bool" where
  "upwards_closed_Kdenote d \<longleftrightarrow>
    (\<forall>n m. (n \<preceq>\<^sub>K m) \<longrightarrow> n \<in> d \<longrightarrow> m \<in> d)"

definition Krelation_stable_Kdenote :: "'w set \<Rightarrow> bool" where
  "Krelation_stable_Kdenote d \<longleftrightarrow>
    (\<forall>w1 w2. (w1 \<preceq>\<^sub>K w2) \<longrightarrow> (w1 \<in> d \<longleftrightarrow> w2 \<in> d))"

end

definition upwards_closed_Kdenote_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow> 'w set \<Rightarrow> bool" where
  "upwards_closed_Kdenote_on W R d \<longleftrightarrow>
    d \<subseteq> W \<and>
    (\<forall>n m. rel_on W R n m \<longrightarrow> n \<in> d \<longrightarrow> m \<in> d)"

lemma upwards_closed_Kdenote_on_UNIV[simp]:
  "upwards_closed_Kdenote_on UNIV R d \<longleftrightarrow>
    Relation.upwards_closed_Kdenote R d"
  unfolding upwards_closed_Kdenote_on_def Relation.upwards_closed_Kdenote_def rel_on_def
  by blast

lemma upwards_closed_Kdenote_on_rel_cong:
  assumes "\<And>x y. x \<in> W \<Longrightarrow> y \<in> W \<Longrightarrow> R x y \<longleftrightarrow> S x y"
  shows "upwards_closed_Kdenote_on W R d \<longleftrightarrow>
    upwards_closed_Kdenote_on W S d"
  using assms unfolding upwards_closed_Kdenote_on_def rel_on_def by blast

definition Krelation_stable_Kdenote_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow> 'w set \<Rightarrow> bool" where
  "Krelation_stable_Kdenote_on W R d \<longleftrightarrow>
    d \<subseteq> W \<and>
    (\<forall>w1 w2. rel_on W R w1 w2 \<longrightarrow>
      (w1 \<in> d \<longleftrightarrow> w2 \<in> d))"

lemma Krelation_stable_Kdenote_on_UNIV[simp]:
  "Krelation_stable_Kdenote_on UNIV R d \<longleftrightarrow>
    Relation.Krelation_stable_Kdenote R d"
  unfolding Krelation_stable_Kdenote_on_def Relation.Krelation_stable_Kdenote_def
    rel_on_def
  by blast

lemma Krelation_stable_Kdenote_on_rel_cong:
  assumes "\<And>x y. x \<in> W \<Longrightarrow> y \<in> W \<Longrightarrow> R x y \<longleftrightarrow> S x y"
  shows "Krelation_stable_Kdenote_on W R d \<longleftrightarrow>
    Krelation_stable_Kdenote_on W S d"
  using assms unfolding Krelation_stable_Kdenote_on_def rel_on_def by blast

type_synonym 'w MonoEnsemble = "'w set"

definition valid_MonoEnsemble ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow> 'w MonoEnsemble \<Rightarrow> bool" where
  "valid_MonoEnsemble W R X \<longleftrightarrow>
    upwards_closed_Kdenote_on W R X"

lemma valid_MonoEnsemble_UNIV[simp]:
  "valid_MonoEnsemble UNIV R X \<longleftrightarrow> Relation.upwards_closed_Kdenote R X"
  unfolding valid_MonoEnsemble_def by simp

locale IdentityKripkeIntuitionisticModel =
  Relation R
  for R :: "'w Relation" (infix "\<preceq>\<^sub>K" 50) +
  assumes Korder_identity: "\<And>m n. m \<preceq>\<^sub>K n \<Longrightarrow> m = n"

locale NoBranchKripkeIntuitionisticModel =
  Relation R
  for R :: "'w Relation" (infix "\<preceq>\<^sub>K" 50) +
  assumes Korder_no_branch:
    "\<And>m1 m2 n. n \<preceq>\<^sub>K m1 \<Longrightarrow> n \<preceq>\<^sub>K m2 \<Longrightarrow>
      m1 \<preceq>\<^sub>K m2 \<or> m2 \<preceq>\<^sub>K m1"

locale BranchJoinKripkeIntuitionisticModel =
  Relation R
  for R :: "'w Relation" (infix "\<preceq>\<^sub>K" 50) +
  assumes Korder_branch_join:
    "\<And>m1 m2 n. n \<preceq>\<^sub>K m1 \<Longrightarrow> n \<preceq>\<^sub>K m2 \<Longrightarrow>
      \<exists>m. m1 \<preceq>\<^sub>K m \<and> m2 \<preceq>\<^sub>K m"

lemma prod_BranchJoinKripkeIntuitionisticModel:
  assumes A: "BranchJoinKripkeIntuitionisticModel RA"
    and B: "BranchJoinKripkeIntuitionisticModel RB"
  shows "BranchJoinKripkeIntuitionisticModel (RelProd RA RB)"
proof
  fix m1 m2 n
  assume n1: "RelProd RA RB n m1" and n2: "RelProd RA RB n m2"
  obtain a1 b1 where m1: "m1 = (a1,b1)" by (cases m1)
  obtain a2 b2 where m2: "m2 = (a2,b2)" by (cases m2)
  obtain an bn where n: "n = (an,bn)" by (cases n)
  have na1: "RA an a1" and na2: "RA an a2"
    and nb1: "RB bn b1" and nb2: "RB bn b2"
    using n1 n2 unfolding n m1 m2 RelProd_def by auto
  interpret A: BranchJoinKripkeIntuitionisticModel RA by fact
  interpret B: BranchJoinKripkeIntuitionisticModel RB by fact
  obtain a where a: "RA a1 a \<and> RA a2 a"
    using A.Korder_branch_join[OF na1 na2] by blast
  obtain b where b: "RB b1 b \<and> RB b2 b"
    using B.Korder_branch_join[OF nb1 nb2] by blast
  show "\<exists>m. RelProd RA RB m1 m \<and> RelProd RA RB m2 m"
    unfolding m1 m2 RelProd_def using a b by auto
qed

lemma fun_BranchJoinKripkeIntuitionisticModel:
  assumes B: "BranchJoinKripkeIntuitionisticModel RB"
  shows "BranchJoinKripkeIntuitionisticModel (pointwise_relation RB)"
proof
  interpret B: BranchJoinKripkeIntuitionisticModel RB by fact
  fix m1 m2 n
  assume n1: "pointwise_relation RB n m1"
    and n2: "pointwise_relation RB n m2"
  have ex: "\<And>x. \<exists>y. RB (m1 x) y \<and> RB (m2 x) y"
  proof -
    fix x
    have h1: "RB (n x) (m1 x)"
      using n1 unfolding pointwise_relation_def by simp
    have h2: "RB (n x) (m2 x)"
      using n2 unfolding pointwise_relation_def by simp
    show "\<exists>y. RB (m1 x) y \<and> RB (m2 x) y"
      by (rule B.Korder_branch_join[OF h1 h2])
  qed
  let ?m = "\<lambda>x. SOME y. RB (m1 x) y \<and> RB (m2 x) y"
  have spec: "\<And>x. RB (m1 x) (?m x) \<and> RB (m2 x) (?m x)"
  proof -
    fix x
    show "RB (m1 x) (?m x) \<and> RB (m2 x) (?m x)"
      by (rule someI_ex, rule ex)
  qed
  have left: "pointwise_relation RB m1 ?m"
    unfolding pointwise_relation_def using spec by simp
  have right: "pointwise_relation RB m2 ?m"
    unfolding pointwise_relation_def using spec by simp
  show "\<exists>m. pointwise_relation RB m1 m \<and> pointwise_relation RB m2 m"
    using left right by blast
qed

lemma isabelle_option00_cases:
  assumes "option00_relation R x y"
  shows "(x = None \<and> y = None) \<or>
    (\<exists>a b. x = Some a \<and> y = Some b \<and> R a b)"
  using assms by cases auto

lemma option00_BranchJoinKripkeIntuitionisticModel:
  assumes A: "BranchJoinKripkeIntuitionisticModel R"
  shows "BranchJoinKripkeIntuitionisticModel (option00_relation R)"
proof
  interpret A: BranchJoinKripkeIntuitionisticModel R by fact
  fix m1 m2 n
  assume n1: "option00_relation R n m1" and n2: "option00_relation R n m2"
  have d1: "(n = None \<and> m1 = None) \<or>
      (\<exists>a b. n = Some a \<and> m1 = Some b \<and> R a b)"
    by (rule isabelle_option00_cases[OF n1])
  have d2: "(n = None \<and> m2 = None) \<or>
      (\<exists>a b. n = Some a \<and> m2 = Some b \<and> R a b)"
    by (rule isabelle_option00_cases[OF n2])
  show "\<exists>m. option00_relation R m1 m \<and> option00_relation R m2 m"
  proof (cases n)
    case None
    have m1: "m1 = None" using d1 None by auto
    have m2: "m2 = None" using d2 None by auto
    show ?thesis unfolding m1 m2
      by (intro exI[of _ None] conjI option00_relation.None_None_option00)
  next
    case (Some a)
    obtain b where m1: "m1 = Some b" and ab: "R a b"
      using d1 Some by auto
    obtain c where m2: "m2 = Some c" and ac: "R a c"
      using d2 Some by auto
    obtain d where bd: "R b d" and cd: "R c d"
      using A.Korder_branch_join[OF ab ac] by blast
    show ?thesis
    proof (rule exI[of _ "Some d"], rule conjI)
      show "option00_relation R m1 (Some d)"
        unfolding m1 by (rule option00_relation.Some_Some_option00, rule bd)
      show "option00_relation R m2 (Some d)"
        unfolding m2 by (rule option00_relation.Some_Some_option00, rule cd)
    qed
  qed
qed

lemma NoBranch2BranchJoin:
  assumes po: "PreOrder R"
    and nb: "NoBranchKripkeIntuitionisticModel R"
  shows "BranchJoinKripkeIntuitionisticModel R"
proof
  interpret nb: NoBranchKripkeIntuitionisticModel R by fact
  fix m1 m2 n
  assume n1: "R n m1" and n2: "R n m2"
  have refl: "Reflexive R" using po by (rule PreOrder_Reflexive)
  have r1: "R m1 m1" and r2: "R m2 m2"
    using refl unfolding Reflexive_def by auto
  from nb.Korder_no_branch[OF n1 n2] show "\<exists>m. R m1 m \<and> R m2 m"
  proof
    assume h: "R m1 m2"
    show ?thesis using h r2 by (intro exI[of _ m2]) simp
  next
    assume h: "R m2 m1"
    show ?thesis using h r1 by (intro exI[of _ m1]) simp
  qed
qed

lemma eq_ikiM: "IdentityKripkeIntuitionisticModel (=)"
  by unfold_locales


interpretation eq_ikiM: IdentityKripkeIntuitionisticModel "(=)"
  by (rule eq_ikiM)



end
