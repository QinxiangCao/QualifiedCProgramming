theory EqDec
  imports "./Idents" "./Support/Dependent_Family" "./Support/Equality_Decision"
begin

context EqDec_Operations
begin

definition equiv_decb :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "equiv_decb x y = eq_dec D x y"

end


context EqDec
begin

lemma equiv_decb_true_eq:
  "equiv_decb x y \<Longrightarrow> x = y"
  by (simp add: equiv_decb_def eq_dec_correct)

lemma eq_equiv_decb_true:
  "x = y \<Longrightarrow> equiv_decb x y"
  by (simp add: equiv_decb_def eq_dec_correct)

lemma equiv_decb_false_neq:
  "\<not> equiv_decb x y \<Longrightarrow> x \<noteq> y"
  by (simp add: equiv_decb_def eq_dec_correct)

lemma neq_equiv_decb_false:
  "x \<noteq> y \<Longrightarrow> \<not> equiv_decb x y"
  by (simp add: equiv_decb_def eq_dec_correct)

end


context EqDec_Operations
begin

definition option_eqdec :: "'a option eq_decision" where
  "option_eqdec = \<lparr>eq_dec =
    (\<lambda>x y. case (x, y) of
      (Some a, Some b) \<Rightarrow> eq_dec D a b
    | (None, None) \<Rightarrow> True
    | _ \<Rightarrow> False)\<rparr>"

end


context EqDec
begin

lemma option_eqdec_valid: "eq_decision_valid option_eqdec"
  by (auto simp: eq_decision_valid_def option_eqdec_def eq_dec_correct
      split: option.splits)

end

definition Z_eqdec :: "int eq_decision" where
  "Z_eqdec = \<lparr>eq_dec = (=)\<rparr>"

definition Pos_eqdec :: "positive eq_decision" where
  "Pos_eqdec = \<lparr>eq_dec = (=)\<rparr>"

definition ident_eqdec :: "ident eq_decision" where
  "ident_eqdec = \<lparr>eq_dec = (=)\<rparr>"

lemma Z_eqdec_valid [simp]: "eq_decision_valid Z_eqdec"
  by (simp add: eq_decision_valid_def Z_eqdec_def)

lemma Pos_eqdec_valid [simp]: "eq_decision_valid Pos_eqdec"
  by (simp add: eq_decision_valid_def Pos_eqdec_def)

lemma ident_eqdec_valid [simp]: "eq_decision_valid ident_eqdec"
  by (simp add: eq_decision_valid_def ident_eqdec_def)

type_synonym fin = nat

definition fin_wf :: "nat \<Rightarrow> fin \<Rightarrow> bool" where
  "fin_wf n i \<longleftrightarrow> i < n"

definition fin_eqdec :: "fin eq_decision" where
  "fin_eqdec = \<lparr>eq_dec = (=)\<rparr>"

fun isabelle_vector_decide :: "'a eq_decision \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "isabelle_vector_decide D [] [] = True"
| "isabelle_vector_decide D (x # xs) (y # ys) =
    (eq_dec D x y \<and> isabelle_vector_decide D xs ys)"
| "isabelle_vector_decide D _ _ = False"

context EqDec_Operations
begin

definition vector_eqdec :: "'a list eq_decision" where
  "vector_eqdec = \<lparr>eq_dec = isabelle_vector_decide D\<rparr>"

end

definition vector_wf :: "nat \<Rightarrow> 'a list \<Rightarrow> bool" where
  "vector_wf n xs \<longleftrightarrow> length xs = n"

lemma fin_eqdec_guarded:
  "fin_wf n x \<Longrightarrow> fin_wf n y \<Longrightarrow>
    (eq_dec fin_eqdec x y \<longleftrightarrow> x = y)"
  by (simp add: fin_eqdec_def)

context EqDec
begin

lemma isabelle_vector_decide_correct:
  shows "isabelle_vector_decide D xs ys \<longleftrightarrow> xs = ys"
proof (induction xs ys rule: list_induct2')
  case 1
  then show ?case by simp
next
  case (2 x xs)
  then show ?case by simp
next
  case (3 y ys)
  then show ?case by simp
next
  case (4 x xs y ys)
  then show ?case by (simp add: eq_dec_correct)
qed

lemma vector_eqdec_valid: "eq_decision_valid vector_eqdec"
  by (simp add: eq_decision_valid_def vector_eqdec_def isabelle_vector_decide_correct)

lemma vector_eqdec_guarded:
  "vector_wf n xs \<Longrightarrow> vector_wf n ys \<Longrightarrow>
    (eq_dec vector_eqdec xs ys \<longleftrightarrow> xs = ys)"
  by (simp add: vector_eqdec_def isabelle_vector_decide_correct)

end

text \<open>
  The five equality-proof eliminators at this source position are deliberately
  erased.  HOL proof terms are not object-language values; see
  @{path "../docs/REPRESENTATION_CONDITIONS.md"}.
\<close>

context EqDec
begin

lemma equiv_dec_refl [simp]: "equiv_decb x x"
  by (simp add: equiv_decb_def eq_dec_correct)

lemma inj_pair2_eqdec:
  assumes "soft_dependent_family.sigma_wf carrier (p, x)"
    "soft_dependent_family.sigma_wf carrier (p, y)"
    "(p, x) = (p, y)"
  shows "x = y"
  using assms by simp

end

hide_const (open) isabelle_vector_decide

end
