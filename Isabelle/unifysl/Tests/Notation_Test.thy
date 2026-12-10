theory Notation_Test
  imports Unifysl.Facade
begin

text \<open>
  The notation is deliberately local to language and judgement locales.  Each
  equality below checks that the readable surface form elaborates to the same
  HOL term as the source-named operation.
\<close>

ML \<open>
  fun assert_notation_hidden source =
    if can (Syntax.read_term @{context}) source
    then error ("Unifysl notation unexpectedly escaped its locale or bundle: " ^ source)
    else ()

  val _ = List.app assert_notation_hidden
    ["x && y", "x || y", "x \<star>\<^sub>p y",
     "x |-- y", "(RA \<Rightarrow>\<^sub>r RB) f g"]
\<close>

locale notation_logic =
  MinimumLanguage impp +
  AndLanguage andp +
  OrLanguage orp +
  IffLanguage iffp +
  NegLanguage negp +
  FalseLanguage falsep +
  TrueLanguage truep
  for impp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and orp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and iffp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and negp :: "'e \<Rightarrow> 'e"
    and falsep :: 'e
    and truep :: 'e

context notation_logic
begin

lemma implication_notation:
  "x \<longrightarrow>\<^sub>p y = impp x y"
  by simp

lemma propositional_notation:
  "(x && y || z) <--> ~~ FF = iffp (orp (andp x y) z) (negp falsep)"
  by simp

lemma mixed_precedence:
  "x && y \<longrightarrow>\<^sub>p z || w = impp (andp x y) (orp z w)"
  by simp

lemma true_notation:
  "TT = truep"
  by simp

end

locale notation_separation =
  SepconLanguage sepcon + WandLanguage wand
  for sepcon :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
    and wand :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"

context notation_separation
begin

lemma separation_notation:
  "x \<star>\<^sub>p y -\<star>\<^sub>p z = wand (sepcon x y) z"
  by simp

end

context CoqPropLanguage
begin

lemma proposition_injection_notation:
  "\<lceil>P\<rceil>\<^sub>p = coq_prop P"
  by simp

end

locale notation_judgements =
  Provable provable +
  Derivable derivable +
  Derivable1 derivable1 +
  LogicEquiv logic_equiv
  for provable :: "'e \<Rightarrow> bool"
    and derivable :: "'e logic_context \<Rightarrow> 'e \<Rightarrow> bool"
    and derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and logic_equiv :: "'e \<Rightarrow> 'e \<Rightarrow> bool"

context notation_judgements
begin

lemma judgement_notation:
  "(\<turnstile>\<^sub>p x) = provable x \<and>
    (\<Phi> |--- x) = derivable \<Phi> x \<and>
    (x |-- y) = derivable1 x y \<and>
    (x --||-- y) = logic_equiv x y"
  by simp

end

context Base.Semantics
begin

lemma satisfaction_notation:
  "(m |= x) = satisfies m x"
  by simp

end

context IdentityKripkeIntuitionisticModel
begin

lemma kripke_relation_notation:
  "(x \<preceq>\<^sub>K y) = R x y"
  by simp

end

context includes unifysl_relation_syntax
begin

lemma respectful_notation:
  "(RA \<Rightarrow>\<^sub>r RB) f g = respectful RA RB f g"
  by simp

end

context demo932
begin

lemma demo932_notation:
  "x && y \<longrightarrow>\<^sub>p z || w = impp (andp x y) (orp z w)"
  by simp

lemma demo932_judgement_notation:
  "(\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) = provable (impp x y) \<and>
    (x |-- y) = derivable1 x y \<and>
    (x --||-- y) = logic_equiv x y"
  by simp

end

context
  fixes p q :: "'e \<Rightarrow> bool"
    and i :: "'e \<Rightarrow> 'e \<Rightarrow> 'e"
begin

interpretation P: Provable p by unfold_locales
interpretation Q: Provable q by unfold_locales
interpretation I: MinimumLanguage i by unfold_locales

notation p ("\<turnstile>\<^sub>p _" [40] 40)
  and q ("\<turnstile>\<^sub>q _" [40] 40)
  and i (infixr "\<longrightarrow>\<^sub>p" 55)

lemma renamed_instance_notation:
  "(\<turnstile>\<^sub>p (x \<longrightarrow>\<^sub>p y)) = p (i x y) \<and>
   (\<turnstile>\<^sub>q (x \<longrightarrow>\<^sub>p y)) = q (i x y)"
  by simp

lemma distinct_instance_notation:
  assumes "p x" "\<not> q x"
  shows "(\<turnstile>\<^sub>p x) \<and> \<not> (\<turnstile>\<^sub>q x)"
  using assms by blast

end

ML \<open>
  val _ = List.app assert_notation_hidden
    ["\<turnstile>\<^sub>p x", "\<turnstile>\<^sub>q x", "x \<longrightarrow>\<^sub>p y"]
\<close>

locale notation_inherited_header = Derivable1 derivable1 + AndLanguage andp
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and andp :: "'e \<Rightarrow> 'e \<Rightarrow> 'e" +
  assumes header_equation:
    "(x |-- (y && z)) \<longleftrightarrow> derivable1 x (andp y z)"

lemma notation_inherited_header_instance:
  "notation_inherited_header d a"
  by unfold_locales simp

lemma theorem_local_notation:
  fixes d (infix "|--" 40)
    and conj (infixl "&&" 65)
  shows "(x |-- (y && z)) = d x (conj y z)"
  by simp

lemma theorem_local_sequent_notation:
  fixes d (infix "|---" 40)
  shows "(\<Phi> |--- x) = d \<Phi> x"
  by simp

ML \<open>
  val _ = List.app assert_notation_hidden
    ["x |-- y", "x && y", "A |--- x", "x \<preceq>\<^sub>K y"]
\<close>

end
