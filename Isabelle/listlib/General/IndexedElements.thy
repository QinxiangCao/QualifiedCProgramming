theory IndexedElements
  imports Forall Length
begin

context
begin

definition is_indexed_elements :: "'a list \<Rightarrow> int list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "is_indexed_elements xs indices ys \<longleftrightarrow>
    list_all2 (\<lambda>i a. Znth_error xs i = Some a) indices ys"

lemma is_indexed_elements_nil: "is_indexed_elements xs [] []"
  by (simp add: is_indexed_elements_def)

lemma is_indexed_elements_cons:
  "Znth_error xs i = Some a \<Longrightarrow> is_indexed_elements xs indices ys \<Longrightarrow>
    is_indexed_elements xs (i # indices) (a # ys)"
  by (simp add: is_indexed_elements_def)

lemma is_indexed_elements_cons_iff:
  "is_indexed_elements xs (i # indices) (a # ys) \<longleftrightarrow>
    Znth_error xs i = Some a \<and> is_indexed_elements xs indices ys"
  by (simp add: is_indexed_elements_def)

lemma is_indexed_elements_app:
  "is_indexed_elements xs is ys \<Longrightarrow> is_indexed_elements xs js zs \<Longrightarrow>
    is_indexed_elements xs (is @ js) (ys @ zs)"
  unfolding is_indexed_elements_def by (rule list_all2_appendI)

lemma is_indexed_elements_app_inv_r:
  "is_indexed_elements xs indices (ys @ zs) \<Longrightarrow>
    \<exists>is js. is_indexed_elements xs is ys \<and> is_indexed_elements xs js zs \<and> indices = is @ js"
  unfolding is_indexed_elements_def by (metis list_all2_append2)

lemma is_indexed_elements_app_inv_l:
  "is_indexed_elements xs (is @ js) ys \<Longrightarrow>
    \<exists>us vs. is_indexed_elements xs is us \<and> is_indexed_elements xs js vs \<and> ys = us @ vs"
  unfolding is_indexed_elements_def by (metis list_all2_append1)

lemma is_indexed_elements_nil_inv_l: "is_indexed_elements xs [] ys \<Longrightarrow> ys = []"
  by (simp add: is_indexed_elements_def)

lemma is_indexed_elements_nil_inv_r: "is_indexed_elements xs is [] \<Longrightarrow> is = []"
  by (simp add: is_indexed_elements_def)

lemma is_indexed_elements_cons_inv_r:
  "is_indexed_elements xs is (a # ys) \<Longrightarrow>
    \<exists>i js. is = i # js \<and> Znth_error xs i = Some a \<and> is_indexed_elements xs js ys"
  unfolding is_indexed_elements_def by (cases "is") auto

lemma is_indexed_elements_cons_inv_l:
  "is_indexed_elements xs (i # is) ys \<Longrightarrow>
    \<exists>a zs. Znth_error xs i = Some a \<and> is_indexed_elements xs is zs \<and> ys = a # zs"
  unfolding is_indexed_elements_def by (cases ys) auto

fun sincr_aux :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "sincr_aux [] x = True"
| "sincr_aux (y # ys) x = (x < y \<and> sincr_aux ys y)"

definition sincr :: "int list \<Rightarrow> bool" where
  "sincr xs = (case xs of [] \<Rightarrow> True | x # ys \<Rightarrow> sincr_aux ys x)"

lemma sincr_app_cons:
  "sincr (xs @ [x]) \<Longrightarrow> sincr (x # ys) \<Longrightarrow> sincr (xs @ x # ys)"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  then show ?case by (cases xs) (auto simp: sincr_def)
qed

private lemma sincr_aux_prefix:
  "sincr_aux (xs @ x # ys) a \<Longrightarrow> sincr_aux (xs @ [x]) a"
  by (induction xs arbitrary: a) auto

private lemma sincr_aux_tail:
  "sincr_aux (xs @ x # ys) a \<Longrightarrow> sincr_aux ys x"
  by (induction xs arbitrary: a) auto

lemma sincr_app_cons_inv1:
  "sincr (xs @ x # ys) \<Longrightarrow> sincr (xs @ [x])"
  by (cases xs) (auto simp: sincr_def intro: sincr_aux_prefix)

lemma sincr_app_cons_inv2:
  "sincr (xs @ x # ys) \<Longrightarrow> sincr (x # ys)"
  by (cases xs) (auto simp: sincr_def intro: sincr_aux_tail)

fun is_subsequence :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "is_subsequence [] ys = True"
| "is_subsequence (x # xs) [] = False"
| "is_subsequence (x # xs) (y # ys) =
    (is_subsequence (x # xs) ys \<or> x = y \<and> is_subsequence xs ys)"

private lemma sincr_aux_map:
  "sincr_aux (map (\<lambda>z. z + k) xs) (x + k) = sincr_aux xs x"
  by (induction xs arbitrary: x) auto

lemma sincr_add_1:
  "sincr xs \<Longrightarrow> sincr (map (\<lambda>z. z + 1) xs)"
  by (cases xs) (simp_all add: sincr_def sincr_aux_map)

lemma sincr_sub_1:
  "sincr xs \<Longrightarrow> sincr (map (\<lambda>z. z - 1) xs)"
  using sincr_aux_map[where k="-1"] by (cases xs) (simp_all add: sincr_def)

lemma sincr_cons:
  "list_all (\<lambda>z. a < z) xs \<Longrightarrow> sincr xs \<Longrightarrow> sincr (a # xs)"
  by (cases xs) (simp_all add: sincr_def)

lemma sincr_cons_tail_Forall_lt:
  "sincr (a # xs) \<Longrightarrow> list_all (\<lambda>b. a < b) xs"
  unfolding sincr_def
  by (induction xs arbitrary: a) (auto simp: list_all_iff intro: less_trans)

lemma sincr_cons_Forall_lt:
  "a0 < a \<Longrightarrow> sincr (a # xs) \<Longrightarrow> list_all (\<lambda>b. a0 < b) (a # xs)"
  using sincr_cons_tail_Forall_lt by (auto simp: list_all_iff intro: less_trans)

lemma is_indexed_elements_range:
  "is_indexed_elements xs indices ys \<Longrightarrow>
    list_all (\<lambda>i. 0 \<le> i \<and> i < Zlength xs) indices"
  unfolding is_indexed_elements_def
  by (induction rule: list_all2_induct) (auto dest: Znth_error_range)

private lemma indexed_shift_up:
  "is_indexed_elements xs is ys \<Longrightarrow>
    is_indexed_elements (a # xs) (map (\<lambda>z. z + 1) is) ys"
  unfolding is_indexed_elements_def
  by (induction rule: list_all2_induct) (auto intro: Znth_error_Some_cons)

private lemma indexed_shift_down:
  assumes "is_indexed_elements (a # xs) is ys" "list_all (\<lambda>i. 0 < i) is"
  shows "is_indexed_elements xs (map (\<lambda>z. z - 1) is) ys"
  using assms unfolding is_indexed_elements_def
proof (induction rule: list_all2_induct)
  case Nil then show ?case by simp
next
  case (Cons i indices b ys)
  have "Znth_error xs (i - 1) = Some b"
    using Cons.hyps(1) Cons.prems
      Znth_error_cons[where n=i and m="i - 1" and x=a and xs=xs]
    by auto
  then show ?case using Cons by simp
qed

theorem is_subsequence_inv:
  "is_subsequence xs ys \<Longrightarrow> \<exists>is. sincr is \<and> is_indexed_elements ys is xs"
proof (induction ys arbitrary: xs)
  case Nil
  then have "xs = []" by (cases xs) auto
  then show ?case by (intro exI[where x="[]"]) (simp add: sincr_def is_indexed_elements_nil)
next
  case (Cons a ys)
  note IH = Cons.IH and prems = Cons.prems
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis by (intro exI[where x="[]"]) (simp add: sincr_def is_indexed_elements_nil)
  next
    case (Cons b zs)
    with prems consider "is_subsequence xs ys" | "b = a" "is_subsequence zs ys" by auto
    then show ?thesis
    proof cases
      case 1
      obtain indices where I: "sincr indices" "is_indexed_elements ys indices xs"
        using IH[OF 1] by blast
      have M: "sincr (map (\<lambda>z. z + 1) indices)" by (rule sincr_add_1[OF I(1)])
      have E: "is_indexed_elements (a # ys) (map (\<lambda>z. z + 1) indices) xs"
        by (rule indexed_shift_up[OF I(2)])
      show ?thesis by (rule exI[where x="map (\<lambda>z. z + 1) indices"]) (use M E in blast)
    next
      case 2
      obtain indices where I: "sincr indices" "is_indexed_elements ys indices zs"
        using IH[OF 2(2)] by blast
      have pos: "list_all (\<lambda>i. 0 < i) (map (\<lambda>z. z + 1) indices)"
        using is_indexed_elements_range[OF I(2)] by (simp add: list_all_iff)
      have "sincr (0 # map (\<lambda>z. z + 1) indices)"
        by (rule sincr_cons[OF pos sincr_add_1[OF I(1)]])
      moreover have "is_indexed_elements (a # ys) (0 # map (\<lambda>z. z + 1) indices) xs"
        using Cons 2 indexed_shift_up[OF I(2)]
        by (simp add: is_indexed_elements_cons_iff Znth_error_cons_0)
      ultimately show ?thesis by blast
    qed
  qed
qed

theorem is_subsequence_spec:
  "sincr indices \<Longrightarrow> is_indexed_elements ys indices xs \<Longrightarrow> is_subsequence xs ys"
proof (induction ys arbitrary: indices xs)
  case Nil
  have "indices = []" using is_indexed_elements_range[OF Nil.prems(2)]
    by (cases indices) auto
  then have "xs = []" using Nil.prems(2) by (simp add: is_indexed_elements_def)
  then show ?case by simp
next
  case (Cons a ys)
  note IH = Cons.IH and prems = Cons.prems
  show ?case
  proof (cases xs)
    case Nil then show ?thesis by simp
  next
    case (Cons b zs)
    have R: "is_indexed_elements (a # ys) indices (b # zs)" using prems(2) Cons by simp
    obtain i js where E: "indices = i # js" "Znth_error (a # ys) i = Some b"
        "is_indexed_elements (a # ys) js zs"
      using is_indexed_elements_cons_inv_r[OF R] by blast
    have S: "sincr (i # js)" using prems(1) E(1) by simp
    have nonneg: "0 \<le> i" using Znth_error_range[OF E(2)] by blast
    show ?thesis
    proof (cases "i = 0")
      case True
      have b: "b = a" using E(2) True by (simp add: Znth_error_cons_0)
      have pos: "list_all (\<lambda>j. 0 < j) js"
        using sincr_cons_tail_Forall_lt[OF S] True by simp
      have tail: "sincr js" using prems(1) E(1) by (cases js) (auto simp: sincr_def)
      have "is_subsequence zs ys"
        by (rule IH[OF sincr_sub_1[OF tail] indexed_shift_down[OF E(3) pos]])
      then show ?thesis using Cons b by simp
    next
      case False
      have I: "0 < i" using nonneg False by arith
      have pos: "list_all (\<lambda>j. 0 < j) indices"
        using sincr_cons_Forall_lt[OF I S] E(1) by simp
      have "is_subsequence xs ys"
        by (rule IH[OF sincr_sub_1[OF prems(1)]
              indexed_shift_down[OF prems(2) pos]])
      then show ?thesis using Cons by simp
    qed
  qed
qed

end

end
