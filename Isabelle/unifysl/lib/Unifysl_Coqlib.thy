theory Unifysl_Coqlib
  imports "./RocqDatatypes"
begin

text \<open>
  Primary Rocq source: Rocq/unifysl/lib/Coqlib.v
  Rocq SHA-256: 4CF3DD33039BD4668E80321A556DF5956768096031246D1EEC9B405AACC69815
  Lean reference: Lean/unifysl/Unifysl/Lib/Coqlib.lean
  Lean SHA-256: C464033BD3C772B973DFC1C54AF5CB37B18EC8CD100C9D4487FC321A722E35EE

  HOL already provides proposition and function extensionality, list lookup,
  and list predicates.  This theory retains the source-facing auxiliary names
  that are not direct library aliases.
\<close>

lemma prop_ext: "(A \<longleftrightarrow> B) \<Longrightarrow> A = B"
  by blast

lemma fin_subset_match:
  assumes match: "\<And>x. X x \<Longrightarrow> \<exists>y. P x y \<and> Y y"
    and xs: "list_all X as"
  shows "\<exists>bs. list_all2 P as bs \<and> list_all Y bs"
  using xs
proof (induction as)
  case Nil
  then show ?case by simp
next
  case (Cons a as)
  from Cons.prems have Xa: "X a" and Xas: "list_all X as" by simp_all
  from Cons.IH[OF Xas] obtain bs where
    bs: "list_all2 P as bs" "list_all Y bs" by blast
  from match[OF Xa] obtain b where b: "P a b" "Y b" by blast
  from b bs show ?case by auto
qed

lemma Forall2_lr_rev:
  "list_all2 (\<lambda>y x. P x y) ys xs \<Longrightarrow> list_all2 P xs ys"
  by (induction rule: list_all2_induct) auto

lemma Forall_app_iff:
  "list_all P (xs @ ys) \<longleftrightarrow> list_all P xs \<and> list_all P ys"
  by simp

inductive remove_rel :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  remove_rel_nil: "remove_rel a [] []"
| remove_rel_cons_eq: "remove_rel a xs ys \<Longrightarrow> remove_rel a (a # xs) ys"
| remove_rel_cons_neq:
    "a \<noteq> b \<Longrightarrow> remove_rel a xs ys \<Longrightarrow>
      remove_rel a (b # xs) (b # ys)"

lemma remove_rel_In:
  "remove_rel x xs ys \<Longrightarrow> x \<notin> set ys"
  by (induction rule: remove_rel.induct) auto

lemma remove_rel_exist:
  "\<exists>ys. remove_rel x xs ys"
proof (induction xs)
  case Nil
  then show ?case by (auto intro: remove_rel.remove_rel_nil)
next
  case (Cons a xs)
  then obtain ys where "remove_rel x xs ys" by blast
  then show ?case
    by (cases "x = a")
      (auto intro: remove_rel.remove_rel_cons_eq remove_rel.remove_rel_cons_neq)
qed

lemma remove_rel_result_belong:
  "remove_rel x xs ys \<Longrightarrow> set ys \<subseteq> set xs"
  by (induction rule: remove_rel.induct) auto

definition isSome :: "'a option \<Rightarrow> bool" where
  "isSome x \<longleftrightarrow> x \<noteq> None"

definition nth_error :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "nth_error xs i = (if i < length xs then Some (xs ! i) else None)"

lemma nth_error_Nil [simp]: "nth_error [] i = None"
  by (simp add: nth_error_def)

lemma nth_error_Cons_0 [simp]: "nth_error (x # xs) 0 = Some x"
  by (simp add: nth_error_def)

lemma nth_error_Cons_Suc [simp]:
  "nth_error (x # xs) (Suc i) = nth_error xs i"
  by (simp add: nth_error_def)

lemma nth_error_in_bounds:
  "i < length xs \<Longrightarrow> \<exists>x. nth_error xs i = Some x"
proof (induction xs arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (cases i) auto
qed

lemma nth_error_app:
  "nth_error (xs @ ys) (length xs + i) = nth_error ys i"
  by (induction xs) auto

lemma nth_error_app1:
  "i < length xs \<Longrightarrow> nth_error (xs @ ys) i = nth_error xs i"
proof (induction xs arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (cases i) auto
qed

lemma nth_error_None_iff:
  "nth_error xs i = None \<longleftrightarrow> length xs \<le> i"
proof (induction xs arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (cases i) auto
qed

lemma Forall_rev:
  "list_all P (rev xs) \<longleftrightarrow> list_all P xs"
  by simp

end
