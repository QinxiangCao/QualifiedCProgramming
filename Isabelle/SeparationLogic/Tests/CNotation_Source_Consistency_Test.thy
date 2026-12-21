theory CNotation_Source_Consistency_Test
  imports Main
begin

text \<open>
  Historical rejected-interface obligations: unconditional AST normalization;
  symmetry/transitivity of rvalue_expr_equiv;
  LE_arrow_field_congr, RE_addr_of_congr and eval_addr_expr_congr (composed into
  field_congr); addr_of_arrow_field_inv; injectivity of RE_const in its type tag.
  These abstract counterarguments are not the current CEnv contract. Current
  eval_addr is an address equality, and equivalence also preserves object type.
  No axioms are added here.
\<close>

lemma typed_address_axioms_conflict:
  fixes make_const :: "int \<Rightarrow> 'tag \<Rightarrow> 'expr"
    and eval :: "'expr \<Rightarrow> int"
    and eqv :: "'expr \<Rightarrow> 'expr \<Rightarrow> bool"
    and field_addr :: "'expr \<Rightarrow> int"
    and tag1 tag2 :: 'tag
    and expression :: 'expr
  assumes eval_addr: "\<And>r t. eqv (make_const (eval r) t) r"
    and sym: "\<And>x y. eqv x y \<Longrightarrow> eqv y x"
    and trans: "\<And>x y z. eqv x y \<Longrightarrow> eqv y z \<Longrightarrow> eqv x z"
    and field_congr: "\<And>x y. eqv x y \<Longrightarrow> field_addr x = field_addr y"
    and field_inv: "\<And>x y. field_addr x = field_addr y \<Longrightarrow> x = y"
    and constructor_inj: "\<And>p a b. make_const p a = make_const p b \<Longrightarrow> a = b"
    and distinct_tags: "tag1 \<noteq> tag2"
  shows False
proof -
  have left: "eqv (make_const (eval expression) tag1) expression"
    by (rule eval_addr)
  have right: "eqv expression (make_const (eval expression) tag2)"
    by (rule sym; rule eval_addr)
  have related: "eqv (make_const (eval expression) tag1) (make_const (eval expression) tag2)"
    by (rule trans[OF left right])
  have equal: "make_const (eval expression) tag1 = make_const (eval expression) tag2"
    by (rule field_inv; rule field_congr[OF related])
  have "tag1 = tag2" by (rule constructor_inj[OF equal])
  with distinct_tags show False by contradiction
qed

lemma source_address_axioms_conflict:
  fixes make_const :: "int \<Rightarrow> 'tag \<Rightarrow> 'expr"
    and eval :: "'expr \<Rightarrow> int"
    and req :: "'expr \<Rightarrow> 'expr \<Rightarrow> bool"
    and leq :: "'lexpr \<Rightarrow> 'lexpr \<Rightarrow> bool"
    and arrow :: "'expr \<Rightarrow> 'field \<Rightarrow> 'lexpr"
    and addr_of :: "'lexpr \<Rightarrow> 'expr"
    and field :: 'field and expression :: 'expr
    and tag1 tag2 :: 'tag
  assumes normal: "\<And>r t. req (make_const (eval r) t) r"
    and sym: "\<And>x y. req x y \<Longrightarrow> req y x"
    and trans: "\<And>x y z. req x y \<Longrightarrow> req y z \<Longrightarrow> req x z"
    and arrow_congr: "\<And>x y f. req x y \<Longrightarrow> leq (arrow x f) (arrow y f)"
    and addr_congr: "\<And>x y. leq x y \<Longrightarrow> req (addr_of x) (addr_of y)"
    and eval_congr: "\<And>x y. req x y \<Longrightarrow> eval x = eval y"
    and field_inv: "\<And>x y f. eval (addr_of (arrow x f)) = eval (addr_of (arrow y f)) \<Longrightarrow> x = y"
    and constructor_inj: "\<And>p a b. make_const p a = make_const p b \<Longrightarrow> a = b"
    and distinct_tags: "tag1 \<noteq> tag2"
  shows False
proof -
  have congr: "\<And>x y. req x y \<Longrightarrow>
    eval (addr_of (arrow x field)) = eval (addr_of (arrow y field))"
    by (rule eval_congr; rule addr_congr; rule arrow_congr)
  have inv: "\<And>x y. eval (addr_of (arrow x field)) = eval (addr_of (arrow y field)) \<Longrightarrow> x = y"
    by (rule field_inv)
  have left: "req (make_const (eval expression) tag1) expression" by (rule normal)
  have right: "req expression (make_const (eval expression) tag2)" by (rule sym; rule normal)
  have related: "req (make_const (eval expression) tag1) (make_const (eval expression) tag2)"
    by (rule trans[OF left right])
  have equal: "make_const (eval expression) tag1 = make_const (eval expression) tag2"
    by (rule inv; rule congr[OF related])
  have "tag1 = tag2" by (rule constructor_inj[OF equal])
  with distinct_tags show False by contradiction
qed

lemma normalization_and_syntactic_field_injectivity_conflict:
  fixes make_const :: "int \<Rightarrow> 'tag \<Rightarrow> 'expr"
    and eval :: "'expr \<Rightarrow> int"
    and req :: "'expr \<Rightarrow> 'expr \<Rightarrow> bool"
    and leq :: "'lexpr \<Rightarrow> 'lexpr \<Rightarrow> bool"
    and arrow :: "'expr \<Rightarrow> 'field \<Rightarrow> 'lexpr"
    and addr_of :: "'lexpr \<Rightarrow> 'expr"
    and field :: 'field and expression :: 'expr and tag :: 'tag
  assumes normal: "\<And>r t. req (make_const (eval r) t) r"
    and arrow_congr: "\<And>x y f. req x y \<Longrightarrow> leq (arrow x f) (arrow y f)"
    and addr_congr: "\<And>x y. leq x y \<Longrightarrow> req (addr_of x) (addr_of y)"
    and eval_congr: "\<And>x y. req x y \<Longrightarrow> eval x = eval y"
    and field_inv: "\<And>x y f. eval (addr_of (arrow x f)) = eval (addr_of (arrow y f)) \<Longrightarrow> x = y"
    and not_constant: "\<And>p. make_const p tag \<noteq> expression"
  shows False
proof -
  have related: "req (make_const (eval expression) tag) expression" by (rule normal)
  have address: "eval (addr_of (arrow (make_const (eval expression) tag) field)) =
      eval (addr_of (arrow expression field))"
    by (rule eval_congr; rule addr_congr; rule arrow_congr[OF related])
  have equal: "make_const (eval expression) tag = expression" by (rule field_inv[OF address])
  from not_constant equal show False by contradiction
qed

end
