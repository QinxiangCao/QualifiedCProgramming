theory SemanticEquiv
  imports
    "./MinimumKripke"
    "./Trivial"
begin

text \<open>
  Rocq: Rocq/unifysl/MinimumLogic/Semantics/SemanticEquiv.v
  Rocq SHA-256: CFDF7B1A756DFF7C5D2A9459D42DF5A4D30B42546E55D55DF09EC90402ED3EB5
  Lean: Lean/unifysl/Unifysl/MinimumLogic/Semantics/SemanticEquiv.lean
  Lean SHA-256: 224628CA0CB9DD1F2C2A9E8D916A676FECF885BE2FCCE545156940B1BF366BB6
\<close>

context
  fixes impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
begin
notation impp (infixr "\<longrightarrow>\<^sub>p" 55)


lemma eqR_KripkeIntuitionistic:
  "KripkeIntuitionisticSemantics unit_Kworlds unit_kMD denotation (=) ()"
  unfolding unit_Kworlds_def unit_kMD_def
  by unfold_locales (auto simp: Relation.upwards_closed_Kdenote_def KripkeSemantics.Kdenotation_def)

context
  assumes T: "TrivialMinimumSemantics impp denotation"
begin
interpretation T: TrivialMinimumSemantics impp denotation by fact

lemma isabelle_Trivial2Kripke_denote:
  shows "KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () (x \<longrightarrow>\<^sub>p y) =
    kripke_impp_on UNIV (=)
      (KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () x)
      (KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () y)"
proof -
  have step1: "KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () (x \<longrightarrow>\<^sub>p y) =
      {m. denotation (x \<longrightarrow>\<^sub>p y) m}"
    unfolding KripkeSemantics.Kdenotation_def by auto
  have step2: "{m. denotation (x \<longrightarrow>\<^sub>p y) m} =
      Trivial.Semantics.impp {m. denotation x m} {m. denotation y m}"
    by (rule T.denote_impp)
  have step3: "Trivial.Semantics.impp {m. denotation x m} {m. denotation y m} =
      kripke_impp_on UNIV (=)
        (KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () x)
        (KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () y)"
    unfolding KripkeSemantics.Kdenotation_def kripke_impp_on_def Trivial.Semantics.impp_def
    by (rule set_eqI) auto
  show ?thesis by (rule trans[OF step1 trans[OF step2 step3]])
qed

lemma Trivial2Kripke:
  shows "KripkeMinimumSemantics impp unit_Kworlds unit_kMD denotation (=) ()"
proof -
  show ?thesis
  proof
    fix x y
    have h: "KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () (x \<longrightarrow>\<^sub>p y) =
      kripke_impp_on UNIV (=)
        (KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () x)
        (KripkeSemantics.Kdenotation (\<lambda>_. UNIV) (\<lambda>_ m. m) denotation () y)"
      by (rule isabelle_Trivial2Kripke_denote)
    show "KripkeSemantics.Kdenotation unit_Kworlds unit_kMD denotation () (x \<longrightarrow>\<^sub>p y) =
      MinimumKripke.Semantics.impp (=) (unit_Kworlds ())
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD denotation () x)
        (KripkeSemantics.Kdenotation unit_Kworlds unit_kMD denotation () y)"
      using h unfolding MinimumKripke.Semantics.impp_def unit_Kworlds_def unit_kMD_def by simp
  qed
qed

end

end

end
