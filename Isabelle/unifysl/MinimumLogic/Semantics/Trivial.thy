theory Trivial
  imports "../Syntax"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/Semantics/Trivial.v
  Rocq SHA-256: 65BA264138159DB9A8615EB87B7393815651CA49C391E19D67DC401D9595D89E
  Lean: Lean/unifysl/Unifysl/MinimumLogic/Semantics/Trivial.lean
  Lean SHA-256: 25059199E8AB644405B79DA513B3D08B1FB679533EA641CE2A312879492C156C
\<close>

locale Semantics
begin

definition impp :: "'m set \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "impp X Y = {m. m \<in> X \<longrightarrow> m \<in> Y}"

end

locale TrivialMinimumSemantics = MinimumLanguage impp + Base.Semantics denotation
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool" +
  assumes denote_impp:
    "\<And>x y. {m. denotation (x \<longrightarrow>\<^sub>p y) m} =
      Trivial.Semantics.impp {m. denotation x m} {m. denotation y m}"

context TrivialMinimumSemantics
begin

lemma sat_impp:
  "(m |= (x \<longrightarrow>\<^sub>p y)) \<longleftrightarrow>
    ((m |= x) \<longrightarrow> (m |= y))"
  using denote_impp[of x y]
  unfolding Base.Semantics.satisfies_def Trivial.Semantics.impp_def by blast

end

end
