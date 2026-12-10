theory sum_proof_lib imports sum_goal begin

lemma prefix_step__plain_loops:
  assumes "0 \<le> i"
  shows "ListLib.sum (Positional.sublist 0 (i+1) xs) =
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0"
proof (cases "nat i < length xs")
  case True
  with assms show ?thesis
    by (simp add: ListLib.sum_def Positional.sublist_def Znth_def
        nat_add_distrib take_Suc_conv_app_nth)
next
  case False
  with assms show ?thesis
    by (simp add: ListLib.sum_def Positional.sublist_def Znth_def
        nat_add_distrib take_all)
qed

lemma prefix_bounds_nat__plain_loops:
  assumes B: "\<And>j. 0 \<le> j \<Longrightarrow> j < int k \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 (int k) xs) \<and>
    ListLib.sum (Positional.sublist 0 (int k) xs) \<le> 100 * int k"
  using B
proof (induction k)
  case 0
  then show ?case by (simp add: Positional.sublist_def ListLib.sum_def)
next
  case (Suc k)
  have T: "0 \<le> ListLib.sum (Positional.sublist 0 (int k) xs) \<and>
    ListLib.sum (Positional.sublist 0 (int k) xs) \<le> 100 * int k"
    by (rule Suc.IH) (use Suc.prems in auto)
  have H: "0 \<le> Znth (int k) xs 0 \<and> Znth (int k) xs 0 < 100"
    by (rule Suc.prems) auto
  have E: "ListLib.sum (Positional.sublist 0 (int (Suc k)) xs) =
      ListLib.sum (Positional.sublist 0 (int k) xs) + Znth (int k) xs 0"
    using prefix_step__plain_loops[of "int k" xs] by (simp add: add.commute)
  show ?case using T H E by (simp; linarith)
qed

lemma prefix_bounds__plain_loops:
  assumes I: "0 \<le> i" "i \<le> n"
    and B: "\<And>j. 0 \<le> j \<Longrightarrow> j < n \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100 * i"
  using prefix_bounds_nat__plain_loops[of "nat i" xs] I B by auto

lemma prefix_sum_bounds__plain_loops:
  fixes xs :: "int list" and i n :: int
  assumes I: "0 \<le> i" "i < n" "n < 100"
    and B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k xs 0 \<and> Znth k xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 \<and>
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 < 10000"
proof -
  have S: "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100*i"
    by (rule prefix_bounds__plain_loops[OF I(1)]) (use I B in auto)
  have C: "0 \<le> Znth i xs 0 \<and> Znth i xs 0 < 100" using I B by blast
  show ?thesis using S C I by linarith
qed

lemma sum_take_step__plain_loops:
  "sum_list (take (Suc n) (xs :: int list)) = sum_list (take n xs) +
    (if n < length xs then xs ! n else 0)"
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases n) (simp_all add: algebra_simps)
qed

lemma sum_prefix_step__plain_loops:
  assumes "0 \<le> i"
  shows "ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 =
    ListLib.sum (Positional.sublist 0 (i + 1) xs)"
  using assms sum_take_step__plain_loops[of "nat i" xs]
  by (simp add: ListLib.sum_def Positional.sublist_def Znth_def nat_add_distrib)

lemma prefix_full__plain_loops:
  "Positional.sublist 0 (Zlength xs) xs = xs"
  by (simp add: Positional.sublist_def Zlength_def)

lemma prefix_step__which_pointer:
  assumes "0 \<le> i"
  shows "ListLib.sum (Positional.sublist 0 (i+1) xs) =
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0"
proof (cases "nat i < length xs")
  case True
  with assms show ?thesis
    by (simp add: ListLib.sum_def Positional.sublist_def Znth_def
        nat_add_distrib take_Suc_conv_app_nth)
next
  case False
  with assms show ?thesis
    by (simp add: ListLib.sum_def Positional.sublist_def Znth_def
        nat_add_distrib take_all)
qed

lemma prefix_bounds_nat__which_pointer:
  assumes B: "\<And>j. 0 \<le> j \<Longrightarrow> j < int k \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 (int k) xs) \<and>
    ListLib.sum (Positional.sublist 0 (int k) xs) \<le> 100 * int k"
  using B
proof (induction k)
  case 0
  then show ?case by (simp add: Positional.sublist_def ListLib.sum_def)
next
  case (Suc k)
  have T: "0 \<le> ListLib.sum (Positional.sublist 0 (int k) xs) \<and>
    ListLib.sum (Positional.sublist 0 (int k) xs) \<le> 100 * int k"
    by (rule Suc.IH) (use Suc.prems in auto)
  have H: "0 \<le> Znth (int k) xs 0 \<and> Znth (int k) xs 0 < 100"
    by (rule Suc.prems) auto
  have E: "ListLib.sum (Positional.sublist 0 (int (Suc k)) xs) =
      ListLib.sum (Positional.sublist 0 (int k) xs) + Znth (int k) xs 0"
    using prefix_step__which_pointer[of "int k" xs] by (simp add: add.commute)
  show ?case using T H E by (simp; linarith)
qed

lemma prefix_bounds__which_pointer:
  assumes I: "0 \<le> i" "i \<le> n"
    and B: "\<And>j. 0 \<le> j \<Longrightarrow> j < n \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100 * i"
  using prefix_bounds_nat__which_pointer[of "nat i" xs] I B by auto

lemma prefix_full__which_pointer:
  "Positional.sublist 0 (Zlength xs) xs = xs"
  by (simp add: Positional.sublist_def Zlength_def)

lemma quotient_exit__which_pointer:
  fixes a n i :: int
  assumes "0 \<le> i" "i \<le> n"
    "zquot ((a + n * 4) - (a + i * 4)) 4 = 0"
  shows "i = n"
proof -
  have E: "(a + n * 4) - (a + i * 4) = (n-i)*4"
    by (simp add: algebra_simps)
  have N: "0 \<le> n-i" using assms by linarith
  have Q: "zquot ((n-i)*4) 4 = n-i"
    using zquot_pos_pos[of "(n-i)*4" 4] N by simp
  have "n-i=0" using assms(3) by (simp only: E Q)
  then show ?thesis by linarith
qed

lemma prefix_step__update:
  assumes "0 \<le> i"
  shows "ListLib.sum (Positional.sublist 0 (i+1) xs) =
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0"
proof (cases "nat i < length xs")
  case True
  with assms show ?thesis
    by (simp add: ListLib.sum_def Positional.sublist_def Znth_def
        nat_add_distrib take_Suc_conv_app_nth)
next
  case False
  with assms show ?thesis
    by (simp add: ListLib.sum_def Positional.sublist_def Znth_def
        nat_add_distrib take_all)
qed

lemma prefix_bounds_nat__update:
  assumes B: "\<And>j. 0 \<le> j \<Longrightarrow> j < int k \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 (int k) xs) \<and>
    ListLib.sum (Positional.sublist 0 (int k) xs) \<le> 100 * int k"
  using B
proof (induction k)
  case 0
  then show ?case by (simp add: Positional.sublist_def ListLib.sum_def)
next
  case (Suc k)
  have T: "0 \<le> ListLib.sum (Positional.sublist 0 (int k) xs) \<and>
    ListLib.sum (Positional.sublist 0 (int k) xs) \<le> 100 * int k"
    by (rule Suc.IH) (use Suc.prems in auto)
  have H: "0 \<le> Znth (int k) xs 0 \<and> Znth (int k) xs 0 < 100"
    by (rule Suc.prems) auto
  have E: "ListLib.sum (Positional.sublist 0 (int (Suc k)) xs) =
      ListLib.sum (Positional.sublist 0 (int k) xs) + Znth (int k) xs 0"
    using prefix_step__update[of "int k" xs] by (simp add: add.commute)
  show ?case using T H E by (simp; linarith)
qed

lemma prefix_bounds__update:
  assumes I: "0 \<le> i" "i \<le> n"
    and B: "\<And>j. 0 \<le> j \<Longrightarrow> j < n \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100 * i"
  using prefix_bounds_nat__update[of "nat i" xs] I B by auto

lemma update_read__update:
  assumes "0 \<le> i" "i < n" "n = Zlength xs"
  shows "Znth i (replace_Znth i (Znth i xs 0)
    (ListLib.zeros i @ Positional.sublist i n xs)) 0 = Znth i xs 0"
proof (rule Znth_replace_Znth_Same)
  show "0 \<le> i" by fact
  show "i < Zlength (ListLib.zeros i @ Positional.sublist i n xs)"
    using assms by (simp add: ListLib.zeros_def Positional.sublist_def)
qed

lemma zeros_tail_read__update:
  assumes "0 \<le> i" "i < n" "n = Zlength xs"
  shows "Znth i (ListLib.zeros i @ Positional.sublist i n xs) 0 = Znth i xs 0"
proof -
  have Z: "Zlength (ListLib.zeros i) = i"
    using assms by (simp add: ListLib.zeros_def)
  have A: "Znth i (ListLib.zeros i @ Positional.sublist i n xs) 0 =
      Znth (i - Zlength (ListLib.zeros i)) (Positional.sublist i n xs) 0"
    by (rule app_Znth2) (simp add: ListLib.zeros_def assms)
  have B: "Znth 0 (Positional.sublist i n xs) 0 = Znth (0+i) xs 0"
    by (rule Znth_sublist) (use assms in auto)
  show ?thesis using A B Z by simp
qed

lemma zeros_tail_step__update:
  assumes I: "0 \<le> i" "i < n" "n = Zlength xs"
  shows "replace_Znth i 0 (replace_Znth i (Znth i xs 0)
    (ListLib.zeros i @ Positional.sublist i n xs)) =
      ListLib.zeros (i+1) @ Positional.sublist (i+1) n xs"
proof -
  have L: "nat i < length xs" using I by simp
  obtain x ys where D: "drop (nat i) xs = x # ys"
    using L by (cases "drop (nat i) xs") auto
  have E: "drop (Suc (nat i)) xs = ys" using D
    by (simp add: drop_Suc drop_tl)
  show ?thesis using I D E
    by (simp add: replace_Znth_def replace_nth_def ListLib.zeros_def
        Positional.sublist_def nat_add_distrib list_update_append replicate_app_Cons_same)
qed
end
