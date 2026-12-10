theory Proper_Relations
  imports Main
begin

text \<open>Shared logical representation of Rocq Morphisms. No type-class
  search or automatic setoid rewriting is implied by these predicates.\<close>

definition respectful ::
  "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> ('c \<Rightarrow> 'd \<Rightarrow> bool) \<Rightarrow>
   ('a \<Rightarrow> 'c) \<Rightarrow> ('b \<Rightarrow> 'd) \<Rightarrow> bool" where
  "respectful RA RB f g \<longleftrightarrow> (\<forall>x y. RA x y \<longrightarrow> RB (f x) (g y))"

definition Proper :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "Proper R x \<longleftrightarrow> R x x"

bundle proper_relation_syntax begin
  notation respectful (infixr "\<Rightarrow>\<^sub>r" 55)
end

unbundle proper_relation_syntax


lemma respectful_rel_fun: "(RA \<Rightarrow>\<^sub>r RB) = rel_fun RA RB"
  by (rule ext, rule ext, simp add: respectful_def rel_fun_def)

lemma ProperI: "R x x \<Longrightarrow> Proper R x"
  unfolding Proper_def .

lemma ProperD: "Proper R x \<Longrightarrow> R x x"
  unfolding Proper_def .

lemma respectfulI:
  "(\<And>x y. RA x y \<Longrightarrow> RB (f x) (g y)) \<Longrightarrow> (RA \<Rightarrow>\<^sub>r RB) f g"
  unfolding respectful_def by blast

lemma respectfulD:
  "(RA \<Rightarrow>\<^sub>r RB) f g \<Longrightarrow> RA x y \<Longrightarrow> RB (f x) (g y)"
  unfolding respectful_def by blast

lemma Proper_respectfulD:
  "Proper (RA \<Rightarrow>\<^sub>r RB) f \<Longrightarrow> RA x y \<Longrightarrow> RB (f x) (f y)"
  unfolding Proper_def respectful_def by blast

text \<open>Explicit proof-use view, not a second public theorem interface.
  Only the two representation definitions are unfolded; no global simp rules
  are installed and no instance search is performed.\<close>

attribute_setup proper_rule = \<open>
  Scan.succeed (Thm.rule_attribute [] (fn context => fn th =>
    let val ctxt = Context.proof_of context
        val packed = Term.exists_subterm (fn Const (n, _) =>
          n = @{const_name Proper} orelse n = @{const_name respectful} | _ => false) (Thm.prop_of th)
    in if packed then th |> Local_Defs.unfold ctxt @{thms Proper_def respectful_def}
      |> Object_Logic.rulify_no_asm ctxt else th end))
\<close> "expand a Proper statement into a kernel-derived application rule"

attribute_setup proper_rule_full = \<open>
  Scan.succeed (Thm.rule_attribute [] (fn context => fn th =>
    let val ctxt = Context.proof_of context
        val packed = Term.exists_subterm (fn Const (n, _) =>
          n = @{const_name Proper} orelse n = @{const_name respectful} | _ => false) (Thm.prop_of th)
    in if packed then th |> Local_Defs.unfold ctxt @{thms Proper_def respectful_def}
      |> Object_Logic.rulify ctxt else th end))
\<close> "HHF proof-use view, also expanding Proper-valued hypotheses"

unbundle no proper_relation_syntax

end
