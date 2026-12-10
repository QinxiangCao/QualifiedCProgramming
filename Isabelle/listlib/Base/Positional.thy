theory Positional
  imports Main
begin

text \<open>
  Mirror of @{path "../../../Rocq/listlib/Base/Positional.v"}.
  Rocq source SHA-256: e684cde823bad5406627506b51e441345ca5c296e89f5362406c9962cef80bf2.
\<close>

definition Zlength :: "'a list \<Rightarrow> int" where
  "Zlength xs = int (length xs)"

declare Zlength_def [simp]

text \<open>Rocq's List.nth takes an index, a list and a default value;
  HOL's List.nth has no default-value parameter.\<close>

abbreviation rocq_nth :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a" where
  "rocq_nth n xs d \<equiv> (if n < length xs then xs ! n else d)"

abbreviation rocq_nth_error :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "rocq_nth_error xs n \<equiv> (if n < length xs then Some (xs ! n) else None)"

abbreviation hd_error :: "'a list \<Rightarrow> 'a option" where
  "hd_error xs \<equiv> (case xs of [] \<Rightarrow> None | x # _ \<Rightarrow> Some x)"

definition Znth :: "int \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a" where
  "Znth n xs d = rocq_nth (nat n) xs d"

definition Znth_error :: "'a list \<Rightarrow> int \<Rightarrow> 'a option" where
  "Znth_error xs n =
    (if 0 \<le> n then rocq_nth_error xs (nat n) else None)"

definition tl_error :: "'a list \<Rightarrow> 'a option" where
  "tl_error xs = rocq_nth_error xs (length xs - 1)"

definition replace_nth :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "replace_nth n xs a = xs[n := a]"

definition replace_Znth :: "int \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "replace_Znth n a xs = replace_nth (nat n) xs a"

definition Nsublist :: "nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "Nsublist lo hi xs = drop lo (take hi xs)"

definition sublist :: "int \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "sublist lo hi xs = drop (nat lo) (take (nat hi) xs)"

context
  fixes d :: 'a
begin

lemma Znth0_cons:
  "Znth 0 (a # xs) d = a"
  by (simp add: Znth_def)

lemma Znth_cons:
  assumes "0 < n"
  shows "Znth n (a # xs) d = Znth (n - 1) xs d"
proof -
  have "nat n = Suc (nat (n - 1))" using assms by simp
  then show ?thesis by (simp add: Znth_def)
qed


lemma Znth_error_cons_0:
  "Znth_error (x # xs) 0 = Some x"
  by (simp add: Znth_error_def)

lemma Znth_error_cons:
  assumes "n \<noteq> 0" "n = m + 1"
  shows "Znth_error (x # xs) n = Znth_error xs m"
  using assms by (auto simp: Znth_error_def nat_add_distrib)

lemma Znth_repeat:
  "Znth i (replicate n d) d = d"
  by (simp add: Znth_def nth_replicate)

lemma Znth_repeat_lt:
  assumes "0 \<le> i" "i < int n"
  shows "Znth i (replicate n d) a = d"
proof -
  have "nat i < n" using assms by simp
  then show ?thesis by (simp add: Znth_def nth_replicate)
qed

lemma replace_Znth_cons:
  assumes "0 < n"
  shows "replace_Znth n a (b # xs) = b # replace_Znth (n - 1) a xs"
proof -
  have "nat n = Suc (nat (n - 1))" using assms by simp
  then show ?thesis by (simp add: replace_Znth_def replace_nth_def)
qed

lemma replace_Znth_Znth:
  "replace_Znth n (Znth n xs a0) xs = xs"
proof (cases "nat n < length xs")
  case True
  then show ?thesis
    by (simp add: replace_Znth_def replace_nth_def Znth_def list_update_id)
next
  case False
  then have "length xs \<le> nat n" by simp
  with False show ?thesis
    by (simp add: replace_Znth_def replace_nth_def Znth_def list_update_beyond)
qed

lemma Znth_replace_Znth_Same:
  assumes "0 \<le> i" "i < Zlength xs"
  shows "Znth i (replace_Znth i v xs) d = v"
proof -
  have "nat i < length xs" using assms by simp
  then show ?thesis
    by (simp add: Znth_def replace_Znth_def replace_nth_def)
qed

lemma Znth_replace_Znth_Diff:
  assumes "0 \<le> i" "i < Zlength xs" "0 \<le> j" "j < Zlength xs" "i \<noteq> j"
  shows "Znth j (replace_Znth i v xs) d = Znth j xs d"
proof -
  have ib: "nat i < length xs" and jb: "nat j < length xs" and neq: "nat i \<noteq> nat j"
    using assms by simp_all
  show ?thesis using ib jb neq
    by (simp add: Znth_def replace_Znth_def replace_nth_def)
qed

lemma Zsublist_nil:
  assumes "b \<le> a"
  shows "sublist a b xs = []"
  using assms by (simp add: sublist_def drop_all)

lemma Zsublist_of_nil:
  "sublist i j ([] :: 'a list) = []"
  by (simp add: sublist_def)

lemma Zsublist_Zsublist:
  assumes "0 \<le> m" "0 \<le> k" "k \<le> i" "i \<le> j - m"
  shows "sublist k i (sublist m j xs) = sublist (k + m) (i + m) xs"
  using assms
  by (simp add: sublist_def drop_take drop_drop min_absorb2 nat_add_distrib)

lemma Zsublist_Zsublist0:
  assumes "0 \<le> k" "k \<le> i" "i \<le> j"
  shows "sublist k i (sublist 0 j xs) = sublist k i xs"
proof -
  have h: "sublist k i (sublist 0 j xs) = sublist (k + 0) (i + 0) xs"
    by (rule Zsublist_Zsublist; use assms in simp)
  then show ?thesis by simp
qed

lemma Zsublist_Zsublist00:
  assumes "0 \<le> i" "i \<le> j"
  shows "sublist 0 i (sublist 0 j xs) = sublist 0 i xs"
proof -
  have h: "sublist 0 i (sublist 0 j xs) = sublist 0 i xs"
    by (rule Zsublist_Zsublist0; use assms in simp)
  then show ?thesis .
qed

lemma nth_firstn:
  assumes "n < m"
  shows "rocq_nth n (take m xs) d = rocq_nth n xs d"
  using assms by (simp add: min_def)

lemma firstn_skipSn:
  assumes "n < length xs"
  shows "xs = take n xs @ rocq_nth n xs d # drop (Suc n) xs"
  using assms by (simp add: id_take_nth_drop)


lemma length_sublist:
  assumes "lo \<le> hi" "hi \<le> length xs"
  shows "length (Nsublist lo hi xs) = hi - lo"
  using assms by (simp add: Nsublist_def)

lemma length_sublist':
  "length (Nsublist i j xs) = min j (length xs) - i"
  by (simp add: Nsublist_def)

lemma nth_sublist:
  assumes "i < hi - lo"
  shows "rocq_nth i (Nsublist lo hi xs) d = rocq_nth (i + lo) xs d"
  using assms by (auto simp: Nsublist_def nth_drop nth_take min_def add.commute)


lemma tl_error_last:
  "tl_error (xs @ [a]) = Some a"
  by (simp add: tl_error_def nth_append)

lemma tl_error_app_skipn_connected:
  assumes "xs \<noteq> []" "ys \<noteq> []" "tl_error xs = hd_error ys"
  shows "tl_error (xs @ drop 1 ys) = tl_error ys"
proof -
  have tl: "\<And>zs. zs \<noteq> [] \<Longrightarrow> tl_error zs = Some (last zs)"
    by (simp add: tl_error_def last_conv_nth)
  show ?thesis
  proof (cases ys)
    case Nil
    with assms show ?thesis by simp
  next
    case (Cons y ys')
    note ys_def = Cons
    show ?thesis
    proof (cases ys')
      case Nil
      with ys_def assms show ?thesis by (simp add: tl_error_def)
    next
      case (Cons z zs)
      have left_ne: "xs @ drop 1 ys \<noteq> []" using ys_def Cons assms by auto
      have "tl_error (xs @ drop 1 ys) = Some (last (xs @ drop 1 ys))"
        by (rule tl[OF left_ne])
      also have "... = Some (last ys)" using ys_def Cons by simp
      also have "... = tl_error ys" using tl[OF assms(2)] by simp
      finally show ?thesis .
    qed
  qed
qed

end

end
