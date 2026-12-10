theory Idents
  imports CompCert_Lib.Coqlib "HOL-Eisbach.Eisbach"
begin

type_synonym ident = positive

definition ident_eq_dec :: "ident \<Rightarrow> ident \<Rightarrow> bool" where
  "ident_eq_dec x y \<longleftrightarrow> x = y"

definition ident_eqb :: "ident \<Rightarrow> ident \<Rightarrow> bool" where
  "ident_eqb x y \<longleftrightarrow> x = y"

lemma ident_eqb_refl [simp]: "ident_eqb x x"
  by (simp add: ident_eqb_def)

lemma ident_eqb_eq [simp]: "ident_eqb x y \<longleftrightarrow> x = y"
  by (simp add: ident_eqb_def)

type_synonym var = positive
type_synonym func = positive

definition var_eqb :: "var \<Rightarrow> var \<Rightarrow> bool" where
  "var_eqb x y \<longleftrightarrow> x = y"

definition func_eqb :: "func \<Rightarrow> func \<Rightarrow> bool" where
  "func_eqb x y \<longleftrightarrow> x = y"

definition var_dec :: "var \<Rightarrow> var \<Rightarrow> bool" where
  "var_dec x y \<longleftrightarrow> x = y"

definition func_dec :: "func \<Rightarrow> func \<Rightarrow> bool" where
  "func_dec x y \<longleftrightarrow> x = y"

lemma var_eqb_eq [simp]: "var_eqb x y \<longleftrightarrow> x = y"
  by (simp add: var_eqb_def)

lemma var_eqb_neq [simp]: "(\<not> var_eqb x y) \<longleftrightarrow> x \<noteq> y"
  by (simp add: var_eqb_def)

lemma func_eqb_eq [simp]: "func_eqb x y \<longleftrightarrow> x = y"
  by (simp add: func_eqb_def)

lemma func_eqb_neq [simp]: "(\<not> func_eqb x y) \<longleftrightarrow> x \<noteq> y"
  by (simp add: func_eqb_def)

lemma var_eqb_refl [simp]: "var_eqb x x"
  by (simp add: var_eqb_def)

lemma func_eqb_refl [simp]: "func_eqb x x"
  by (simp add: func_eqb_def)

method var_destruct for x :: var and y :: var =
  (cases "x = y")

end
