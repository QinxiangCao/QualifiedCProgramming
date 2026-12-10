theory sum_proof_lib imports sum_goal begin

lemma prefix_step__plain_for:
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

lemma prefix_bounds_nat__plain_for:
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
    using prefix_step__plain_for[of "int k" xs] by (simp add: add.commute)
  show ?case using T H E by (simp; linarith)
qed

lemma prefix_bounds__plain_for:
  assumes I: "0 \<le> i" "i \<le> n"
    and B: "\<And>j. 0 \<le> j \<Longrightarrow> j < n \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100 * i"
  using prefix_bounds_nat__plain_for[of "nat i" xs] I B by auto

lemma prefix_sum_bounds__plain_for:
  fixes xs :: "int list" and i n :: int
  assumes I: "0 \<le> i" "i < n" "n < 100"
    and B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k xs 0 \<and> Znth k xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 \<and>
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 < 10000"
proof -
  have S: "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100*i"
    by (rule prefix_bounds__plain_for[OF I(1)]) (use I B in auto)
  have C: "0 \<le> Znth i xs 0 \<and> Znth i xs 0 < 100" using I B by blast
  show ?thesis using S C I by linarith
qed

lemma sum_take_step__plain_for:
  "sum_list (take (Suc n) (xs :: int list)) = sum_list (take n xs) +
    (if n < length xs then xs ! n else 0)"
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases n) (simp_all add: algebra_simps)
qed

lemma sum_prefix_step__plain_for:
  assumes "0 \<le> i"
  shows "ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 =
    ListLib.sum (Positional.sublist 0 (i + 1) xs)"
  using assms sum_take_step__plain_for[of "nat i" xs]
  by (simp add: ListLib.sum_def Positional.sublist_def Znth_def nat_add_distrib)

lemma prefix_full__plain_for:
  "Positional.sublist 0 (Zlength xs) xs = xs"
  by (simp add: Positional.sublist_def Zlength_def)

lemma prefix_step__do_while_which:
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

lemma prefix_bounds_nat__do_while_which:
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
    using prefix_step__do_while_which[of "int k" xs] by (simp add: add.commute)
  show ?case using T H E by (simp; linarith)
qed

lemma prefix_bounds__do_while_which:
  assumes I: "0 \<le> i" "i \<le> n"
    and B: "\<And>j. 0 \<le> j \<Longrightarrow> j < n \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100 * i"
  using prefix_bounds_nat__do_while_which[of "nat i" xs] I B by auto

lemma prefix_sum_bounds__do_while_which:
  fixes xs :: "int list" and i n :: int
  assumes I: "0 \<le> i" "i < n" "n < 100"
    and B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k xs 0 \<and> Znth k xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 \<and>
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 < 10000"
proof -
  have S: "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100*i"
    by (rule prefix_bounds__do_while_which[OF I(1)]) (use I B in auto)
  have C: "0 \<le> Znth i xs 0 \<and> Znth i xs 0 < 100" using I B by blast
  show ?thesis using S C I by linarith
qed

lemma sum_take_step__do_while_which:
  "sum_list (take (Suc n) (xs :: int list)) = sum_list (take n xs) +
    (if n < length xs then xs ! n else 0)"
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases n) (simp_all add: algebra_simps)
qed

lemma sum_prefix_step__do_while_which:
  assumes "0 \<le> i"
  shows "ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 =
    ListLib.sum (Positional.sublist 0 (i + 1) xs)"
  using assms sum_take_step__do_while_which[of "nat i" xs]
  by (simp add: ListLib.sum_def Positional.sublist_def Znth_def nat_add_distrib)

lemma prefix_full__do_while_which:
  "Positional.sublist 0 (Zlength xs) xs = xs"
  by (simp add: Positional.sublist_def Zlength_def)

lemma prefix_step__update_pointer:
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

lemma prefix_bounds_nat__update_pointer:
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
    using prefix_step__update_pointer[of "int k" xs] by (simp add: add.commute)
  show ?case using T H E by (simp; linarith)
qed

lemma prefix_bounds__update_pointer:
  assumes I: "0 \<le> i" "i \<le> n"
    and B: "\<And>j. 0 \<le> j \<Longrightarrow> j < n \<Longrightarrow>
      0 \<le> Znth j xs 0 \<and> Znth j xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100 * i"
  using prefix_bounds_nat__update_pointer[of "nat i" xs] I B by auto

lemma prefix_sum_bounds__update_pointer:
  fixes xs :: "int list" and i n :: int
  assumes I: "0 \<le> i" "i < n" "n < 100"
    and B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k xs 0 \<and> Znth k xs 0 < 100"
  shows "0 \<le> ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 \<and>
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0 < 10000"
proof -
  have S: "0 \<le> ListLib.sum (Positional.sublist 0 i xs) \<and>
    ListLib.sum (Positional.sublist 0 i xs) \<le> 100*i"
    by (rule prefix_bounds__update_pointer[OF I(1)]) (use I B in auto)
  have C: "0 \<le> Znth i xs 0 \<and> Znth i xs 0 < 100" using I B by blast
  show ?thesis using S C I by linarith
qed

lemma prefix_full__update_pointer:
  "Positional.sublist 0 (Zlength xs) xs = xs"
  by (simp add: Positional.sublist_def Zlength_def)

lemma quotient_exit__update_pointer:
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

lemma pure_frame_1__update_pointer:
  fixes R :: "'a set"
  assumes "P"
  shows "DerivedNamesSig.derivable1
    (DerivedNamesSig.andp DerivedNamesSig.truep R)
    (DerivedNamesSig.andp (DerivedNamesSig.coq_prop P) R)"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  apply (intro allI impI)
  subgoal premises H for m
  proof -
    have MR: "m \<in> R"
      using H by (simp only: mem_Collect_eq; blast)
    show ?thesis using assms MR by (simp only: mem_Collect_eq; blast)
  qed
  done

lemma pure_frame_2__update_pointer:
  fixes R :: "'a set"
  assumes "P" "Q"
  shows "DerivedNamesSig.derivable1
    (DerivedNamesSig.andp DerivedNamesSig.truep R)
    (DerivedNamesSig.andp (DerivedNamesSig.andp (DerivedNamesSig.coq_prop P) (DerivedNamesSig.coq_prop Q)) R)"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  apply (intro allI impI)
  subgoal premises H for m
  proof -
    have MR: "m \<in> R"
      using H by (simp only: mem_Collect_eq; blast)
    show ?thesis using assms MR by (simp only: mem_Collect_eq; blast)
  qed
  done

lemma pure_frame_3__update_pointer:
  fixes R :: "'a set"
  assumes "P" "Q" "S"
  shows "DerivedNamesSig.derivable1
    (DerivedNamesSig.andp DerivedNamesSig.truep R)
    (DerivedNamesSig.andp (DerivedNamesSig.andp (DerivedNamesSig.andp (DerivedNamesSig.coq_prop P) (DerivedNamesSig.coq_prop Q)) (DerivedNamesSig.coq_prop S)) R)"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  apply (intro allI impI)
  subgoal premises H for m
  proof -
    have MR: "m \<in> R"
      using H by (simp only: mem_Collect_eq; blast)
    show ?thesis using assms MR by (simp only: mem_Collect_eq; blast)
  qed
  done
end
