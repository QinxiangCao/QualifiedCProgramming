theory memory_proof_lib imports memory_goal begin

lemma assertion_eq__forward:
  "DerivedNamesSig.logic_equiv P Q \<Longrightarrow> P = Q"
  unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
  by auto

lemma assertion_eq__backward_fill:
  "DerivedNamesSig.logic_equiv P Q \<Longrightarrow> P = Q"
  unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
  by auto
end
