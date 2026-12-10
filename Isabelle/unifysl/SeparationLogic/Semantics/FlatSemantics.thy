theory FlatSemantics
  imports
    "./EmpSemantics"
    "./WeakSemantics"
    "./StrongSemantics"
    "../SeparationLogicSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Semantics/FlatSemantics.v
  Rocq SHA-256: 0A81499A8C32DB25C37215D62ED36A83E071B76309DEDAD26FF16377F1B8E687
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Semantics/FlatSemantics.lean
  Lean SHA-256: 6DF158A89874B0F75B031E95DD5A72963693E9657DE08CDDB13130607DBB2224
\<close>

locale SepconSemantics =
  SepconLanguage sepcon + Join join + KripkeSemantics Kworlds build_model denotation
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
    and Kworlds :: "'k \<Rightarrow> 'w set" and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_sepcon:
    "\<And>x y. KripkeSemantics.Kdenotation Kworlds build_model denotation M (x \<star>\<^sub>p y) =
      WeakSemantics_sepcon_on (Kworlds M) join
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"

locale WandSemantics =
  WandLanguage wand + Join join + KripkeSemantics Kworlds build_model denotation
  for wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
    and Kworlds :: "'k \<Rightarrow> 'w set" and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_wand:
    "\<And>x y. KripkeSemantics.Kdenotation Kworlds build_model denotation M (x -\<star>\<^sub>p y) =
      WeakSemantics_wand_on (Kworlds M) join
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"

locale EmpSemantics =
  EmpLanguage emp + Unit unit_pred + KripkeSemantics Kworlds build_model denotation
  for emp :: 'e and unit_pred :: "'w \<Rightarrow> bool"
    and Kworlds :: "'k \<Rightarrow> 'w set" and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and M :: 'k and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_emp:
    "KripkeSemantics.Kdenotation Kworlds build_model denotation M emp =
      EmpSemantics_emp_on (Kworlds M) unit_pred"

context Base.Semantics
begin

lemma sat_sepcon:
  fixes sepcon (infixl "\<star>\<^sub>p" 65)
  assumes S: "SepconSemantics sepcon join Kworlds build_model M denotation"
    and mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (x \<star>\<^sub>p y)) \<longleftrightarrow>
    (\<exists>m1 m2. join_on (Kworlds M) join m1 m2 m \<and>
      ((build_model M m1) |= x) \<and>
      ((build_model M m2) |= y))"
proof -
  have den:
    "KripkeSemantics.Kdenotation Kworlds build_model denotation M (x \<star>\<^sub>p y) =
      WeakSemantics_sepcon_on (Kworlds M) join
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"
    by (rule SepconSemantics.denote_sepcon[OF S])
  have mem:
    "m \<in> KripkeSemantics.Kdenotation Kworlds build_model denotation M (x \<star>\<^sub>p y) \<longleftrightarrow>
      m \<in> WeakSemantics_sepcon_on (Kworlds M) join
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"
    by (simp only: den)
  show ?thesis
    using mem mw
    unfolding KripkeSemantics.Kdenotation_def WeakSemantics_sepcon_on_def
      WeakSemantics_sepcon_def Base.Semantics.satisfies_def
    by auto
qed

lemma sat_wand:
  fixes wand (infixr "-\<star>\<^sub>p" 55)
  assumes S: "WandSemantics wand join Kworlds build_model M denotation"
    and mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= (x -\<star>\<^sub>p y)) \<longleftrightarrow>
    (\<forall>m1 m2. join_on (Kworlds M) join m m1 m2 \<longrightarrow>
      ((build_model M m1) |= x) \<longrightarrow>
      ((build_model M m2) |= y))"
proof -
  have den:
    "KripkeSemantics.Kdenotation Kworlds build_model denotation M (x -\<star>\<^sub>p y) =
      WeakSemantics_wand_on (Kworlds M) join
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"
    by (rule WandSemantics.denote_wand[OF S])
  have mem:
    "m \<in> KripkeSemantics.Kdenotation Kworlds build_model denotation M (x -\<star>\<^sub>p y) \<longleftrightarrow>
      m \<in> WeakSemantics_wand_on (Kworlds M) join
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"
    by (simp only: den)
  have lhs_mem:
    "((build_model M m) |= (x -\<star>\<^sub>p y)) \<longleftrightarrow>
      m \<in> KripkeSemantics.Kdenotation Kworlds build_model denotation M (x -\<star>\<^sub>p y)"
    using mw unfolding KripkeSemantics.Kdenotation_def Base.Semantics.satisfies_def by simp
  have rhs_mem:
    "(\<forall>m1 m2. join_on (Kworlds M) join m m1 m2 \<longrightarrow>
        ((build_model M m1) |= x) \<longrightarrow>
        ((build_model M m2) |= y)) \<longleftrightarrow>
      m \<in> WeakSemantics_wand_on (Kworlds M) join
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)
        (KripkeSemantics.Kdenotation Kworlds build_model denotation M y)"
    using mw
    unfolding KripkeSemantics.Kdenotation_def WeakSemantics_wand_on_def
      WeakSemantics_wand_def Base.Semantics.satisfies_def
    by auto
  show ?thesis using lhs_mem mem rhs_mem by blast
qed

lemma sat_emp:
  assumes S: "EmpSemantics emp unit_pred Kworlds build_model M denotation"
    and mw: "m \<in> Kworlds M"
  shows "((build_model M m) |= emp) \<longleftrightarrow> unit_pred m"
proof -
  have den:
    "KripkeSemantics.Kdenotation Kworlds build_model denotation M emp =
      EmpSemantics_emp_on (Kworlds M) unit_pred"
    by (rule EmpSemantics.denote_emp[OF S])
  have mem:
    "m \<in> KripkeSemantics.Kdenotation Kworlds build_model denotation M emp \<longleftrightarrow>
      m \<in> EmpSemantics_emp_on (Kworlds M) unit_pred"
    by (simp only: den)
  show ?thesis
    using mem mw unfolding KripkeSemantics.Kdenotation_def EmpSemantics_emp_on_def
      EmpSemantics_emp_def Base.Semantics.satisfies_def
    by simp
qed

end


end
