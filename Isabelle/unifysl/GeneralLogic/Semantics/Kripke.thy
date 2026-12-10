theory Kripke
  imports "../KripkeModel"
begin

text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/Semantics/Kripke.v
  Rocq SHA-256: F43B9109299B62C71101C4997B8D46656D4655B4CF651743788851A17A07AA02
  Lean: Lean/unifysl/Unifysl/GeneralLogic/Semantics/Kripke.lean
  Lean SHA-256: 30FFC07CF6C0FE848197F0CA88F4A2C7B96FE29968E8665D1DDB92C4F3D91567
\<close>

locale KripkeIntuitionisticSemantics =
  KripkeSemantics Kworlds build_model denotation + Relation R
  for Kworlds :: "('k, 'w) type_family"
    and build_model :: "'k \<Rightarrow> 'w \<Rightarrow> 'm"
    and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and R :: "'w Relation" +
  fixes M :: 'k
  assumes denote_closed:
    "\<And>x. upwards_closed_Kdenote_on (Kworlds M) R
      (KripkeSemantics.Kdenotation Kworlds build_model denotation M x)"

begin

notation R (infix "\<preceq>\<^sub>K" 50)

lemma sat_mono:
  assumes mn: "m \<preceq>\<^sub>K n"
    and sat: "build_model M m |= x"
    and m_world: "m \<in> Kworlds M"
    and n_world: "n \<in> Kworlds M"
  shows "build_model M n |= x"
proof -
  have m_in: "m \<in> Kdenotation M x"
    using sat m_world unfolding Kdenotation_def Base.Semantics.satisfies_def by simp
  have n_in: "n \<in> Kdenotation M x"
    using denote_closed[of x] mn m_in
    unfolding upwards_closed_Kdenote_on_def rel_on_def using m_world n_world by blast
  show ?thesis using n_in n_world unfolding Kdenotation_def Base.Semantics.satisfies_def by simp
qed

end

end
