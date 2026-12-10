theory PropositionalTrivial
  imports
    "../../MinimumLogic/Semantics/Trivial"
    "../PropositionalSyntax"
begin

text \<open>
  Rocq: Rocq/unifysl/PropositionalLogic/Semantics/Trivial.v
  Rocq SHA-256: 46ABB843EDAFB4D0EE6A3BA79961919CB1C3226866C1E8106813697ED76435FA
  Lean: Lean/unifysl/Unifysl/PropositionalLogic/Semantics/Trivial.lean
  Lean SHA-256: A073313516EC4955AF18CF56A9D15E17470754A865835BA845D565D76648B872

  The source basename Trivial collides with MinimumLogic/Semantics/Trivial
  when the soundness theory imports both.  Only the Isabelle theory basename
  is qualified.  Definitions in the assumption-free @{text Semantics} locale carry
  the source computation directly, without an alternative implementation API.
  Same_set is ordinary HOL set equality.
\<close>

locale Semantics
begin

definition andp :: "'m set \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "andp X Y = {m. m \<in> X \<and> m \<in> Y}"

definition orp :: "'m set \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "orp X Y = {m. m \<in> X \<or> m \<in> Y}"

definition falsep :: "'m set" where
  "falsep = {}"

definition truep :: "'m set" where
  "truep = UNIV"

definition iffp :: "'m set \<Rightarrow> 'm set \<Rightarrow> 'm set" where
  "iffp X Y = {m. (m \<in> X) = (m \<in> Y)}"

definition negp :: "'m set \<Rightarrow> 'm set" where
  "negp X = {m. m \<notin> X}"

end

locale AndSemantics =
  Base.Semantics denotation + AndLanguage andp
  for denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes denote_andp:
    "\<And>x y. {m. denotation (x && y) m} =
      PropositionalTrivial.Semantics.andp {m. denotation x m} {m. denotation y m}"

locale OrSemantics =
  Base.Semantics denotation + OrLanguage orp
  for denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes denote_orp:
    "\<And>x y. {m. denotation (x || y) m} =
      PropositionalTrivial.Semantics.orp {m. denotation x m} {m. denotation y m}"

locale FalseSemantics =
  Base.Semantics denotation + FalseLanguage falsep
  for denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and falsep :: 'e +
  assumes denote_falsep: "{m. denotation falsep m} = PropositionalTrivial.Semantics.falsep"

locale TrueSemantics =
  Base.Semantics denotation + TrueLanguage truep
  for denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and truep :: 'e +
  assumes denote_truep: "{m. denotation truep m} = PropositionalTrivial.Semantics.truep"

locale IffSemantics =
  Base.Semantics denotation + IffLanguage iffp
  for denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes denote_iffp:
    "\<And>x y. {m. denotation (x <--> y) m} =
      PropositionalTrivial.Semantics.iffp {m. denotation x m} {m. denotation y m}"

locale NegSemantics =
  Base.Semantics denotation + NegLanguage negp
  for denotation :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
    and negp :: "'e \<Rightarrow> 'e" +
  assumes denote_negp:
    "\<And>x. {m. denotation (~~ x) m} = PropositionalTrivial.Semantics.negp {m. denotation x m}"

context AndSemantics
begin

lemma sat_andp:
  "(m |= (x && y)) \<longleftrightarrow>
    ((m |= x) \<and> (m |= y))"
  using denote_andp[of x y]
  unfolding Base.Semantics.satisfies_def PropositionalTrivial.Semantics.andp_def by blast

end

context OrSemantics
begin

lemma sat_orp:
  "(m |= (x || y)) \<longleftrightarrow>
    ((m |= x) \<or> (m |= y))"
  using denote_orp[of x y]
  unfolding Base.Semantics.satisfies_def PropositionalTrivial.Semantics.orp_def by blast

end

context FalseSemantics
begin

lemma sat_falsep:
  "(m |= (FF)) \<longleftrightarrow> False"
  using denote_falsep
  unfolding Base.Semantics.satisfies_def PropositionalTrivial.Semantics.falsep_def by blast

end

context TrueSemantics
begin

lemma sat_truep:
  "(m |= (TT)) \<longleftrightarrow> True"
  using denote_truep
  unfolding Base.Semantics.satisfies_def PropositionalTrivial.Semantics.truep_def by blast

end

context IffSemantics
begin

lemma sat_iffp:
  "(m |= (x <--> y)) \<longleftrightarrow>
    ((m |= x) \<longleftrightarrow> (m |= y))"
  using denote_iffp[of x y]
  unfolding Base.Semantics.satisfies_def PropositionalTrivial.Semantics.iffp_def by blast

end

context NegSemantics
begin

lemma sat_negp:
  "(m |= (~~ x)) \<longleftrightarrow> \<not> (m |= x)"
  using denote_negp[of x]
  unfolding Base.Semantics.satisfies_def PropositionalTrivial.Semantics.negp_def by blast

end


end
