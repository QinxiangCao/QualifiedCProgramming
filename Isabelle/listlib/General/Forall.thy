theory Forall
  imports "../Base/Positional"
begin

lemma Forall2_split:
  assumes "list_all2 P xs ys"
  shows "list_all2 P (take n xs) (take n ys) \<and>
    list_all2 P (drop n xs) (drop n ys)"
  using assms
proof (induction n arbitrary: xs ys)
  case 0 then show ?case by simp
next
  case (Suc n)
  then show ?case
    by (cases xs; cases ys; auto)
qed

lemma Forall2_congr:
  assumes step: "\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow>
      p x y \<Longrightarrow> p' x y"
    and related: "list_all2 p xs ys"
  shows "list_all2 p' xs ys"
  using related step
proof (induction arbitrary: rule: list_all2_induct)
  case Nil show ?case by simp
next
  case (Cons x y xs ys)
  show ?case by (simp add: Cons.IH Cons.prems Cons.hyps)
qed

lemma Forall2_cons_nil_l:
  "list_all2 R [] xs \<Longrightarrow> xs = []"
  by (cases xs; simp)

lemma Forall2_cons_nil_inv_l:
  "list_all2 R [x] ys \<Longrightarrow> \<exists>y. ys = [y] \<and> R x y"
  by (cases ys; auto)

lemma Forall2_cons_inv_l:
  "list_all2 R (x # xs) ys \<Longrightarrow>
    \<exists>y ys'. ys = y # ys' \<and> R x y \<and> list_all2 R xs ys'"
  by (cases ys; auto)

lemma Forall2_cons_nil_r:
  "list_all2 R xs [] \<Longrightarrow> xs = []"
  by (cases xs; simp)

lemma Forall2_cons_nil_inv_r:
  "list_all2 R xs [y] \<Longrightarrow> \<exists>x. xs = [x] \<and> R x y"
  by (cases xs; auto)

lemma Forall2_cons_inv_r:
  "list_all2 R xs (y # ys) \<Longrightarrow>
    \<exists>x xs'. xs = x # xs' \<and> R x y \<and> list_all2 R xs' ys"
  by (cases xs; auto)

lemma Forall2_nth_iff:
  "list_all2 P xs ys \<longleftrightarrow>
    length xs = length ys \<and>
    (\<forall>n < length xs. P (xs ! n) (ys ! n))"
  by (simp add: list_all2_conv_all_nth)

lemma Forall2_map1:
  "list_all2 (\<lambda>x y. P (f x) y) xs ys \<longleftrightarrow>
    list_all2 P (map f xs) ys"
  by (simp add: list_all2_map1)

lemma Forall2_map2:
  "list_all2 (\<lambda>x y. P x (f y)) xs ys \<longleftrightarrow>
    list_all2 P xs (map f ys)"
  by (simp add: list_all2_map2)

theorem Forall2_and:
  assumes "list_all2 R1 xs ys" and "list_all2 R2 xs ys"
  shows "list_all2 (\<lambda>a b. R1 a b \<and> R2 a b) xs ys"
  using assms by (auto simp: list_all2_conv_all_nth)

theorem Forall2_and_inv:
  assumes "list_all2 (\<lambda>a b. R1 a b \<and> R2 a b) xs ys"
  shows "list_all2 R1 xs ys \<and> list_all2 R2 xs ys"
  using assms by (auto simp: list_all2_conv_all_nth)

theorem Forall2_and_Forall_l:
  assumes "list_all P xs" and "list_all2 R xs ys"
  shows "list_all2 (\<lambda>a b. P a \<and> R a b) xs ys"
proof -
  from assms(2) have lengths: "length xs = length ys"
    by (rule list_all2_lengthD)
  show ?thesis
    unfolding list_all2_conv_all_nth
  proof
    show "length xs = length ys" by (rule lengths)
  next
    show "\<forall>n < length xs. P (xs ! n) \<and> R (xs ! n) (ys ! n)"
    proof (intro allI impI)
      fix n assume n: "n < length xs"
      have R: "R (xs ! n) (ys ! n)"
        using assms(2) n by (rule list_all2_nthD)
      have allP: "\<forall>x \<in> set xs. P x"
        using assms(1) by (simp add: list_all_iff)
      have P: "P (xs ! n)"
        by (rule allP[rule_format], rule nth_mem[OF n])
      show "P (xs ! n) \<and> R (xs ! n) (ys ! n)" by (rule conjI[OF P R])
    qed
  qed
qed

theorem Forall2_and_Forall_r:
  assumes "list_all2 R xs ys" and "list_all P xs"
  shows "list_all2 (\<lambda>a b. R a b \<and> P a) xs ys"
proof -
  from assms(1) have lengths: "length xs = length ys"
    by (rule list_all2_lengthD)
  show ?thesis
    unfolding list_all2_conv_all_nth
  proof
    show "length xs = length ys" by (rule lengths)
  next
    show "\<forall>n < length xs. R (xs ! n) (ys ! n) \<and> P (xs ! n)"
    proof (intro allI impI)
      fix n assume n: "n < length xs"
      have R: "R (xs ! n) (ys ! n)"
        using assms(1) n by (rule list_all2_nthD)
      have allP: "\<forall>x \<in> set xs. P x"
        using assms(2) by (simp add: list_all_iff)
      have P: "P (xs ! n)"
        by (rule allP[rule_format], rule nth_mem[OF n])
      show "R (xs ! n) (ys ! n) \<and> P (xs ! n)" by (rule conjI[OF R P])
    qed
  qed
qed

lemma Forall_in_cons:
  assumes "list_all (\<lambda>x. x \<in> set (e # l)) xs" and "e \<notin> set xs"
  shows "list_all (\<lambda>x. x \<in> set l) xs"
  using assms by (auto simp: list_all_iff)

end
