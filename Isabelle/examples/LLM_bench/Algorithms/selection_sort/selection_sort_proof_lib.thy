theory selection_sort_proof_lib imports selection_sort_goal begin

lemma swap_mset__selection:
  fixes a :: "int list" and i j :: int
  assumes "0 \<le> i" "i < j" "j < Zlength a"
  shows "mset (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)) = mset a"
proof -
  have I: "nat i < length a" and J: "nat j < length a" using assms by auto
  show ?thesis using I J
    by (simp add: replace_Znth_def replace_nth_def Znth_def mset_swap)
qed

lemma swap_prefix__selection:
  fixes a :: "int list" and i j :: int
  assumes "0 \<le> i" "i < j"
  shows "sublist 0 i (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)) = sublist 0 i a"
  using assms by (simp add: sublist_def replace_Znth_def replace_nth_def take_update_cancel)

lemma swap_minimum__selection:
  fixes a :: "int list" and i j :: int
  assumes I: "0 \<le> i" and IJ: "i < j" and J: "j < Zlength a"
    and LESS: "Znth j a 0 < Znth i a 0"
    and MIN: "selection_minimum (sublist i j a) (Znth i a 0)"
  shows "selection_minimum (sublist i (j+1) (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)))
    (Znth i (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)) 0)"
proof -
  let ?b = "replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)"
  have LEN: "Zlength ?b = Zlength a" by (simp add: replace_Znth_def replace_nth_def)
  have BI: "0 \<le> i" "i < Zlength a" and BJ: "0 \<le> j" "j < Zlength a" using I IJ J by linarith+
  have N: "nat i \<noteq> nat j" using I IJ by simp
  have NI: "nat i < length a" and NJ: "nat j < length a" using BI BJ by auto
  have AT: "Znth i ?b 0 = Znth j a 0"
    using NI NJ N by (simp add: Znth_def replace_Znth_def replace_nth_def)
  have OLD: "\<forall>k. i \<le> k \<and> k < j \<longrightarrow> Znth i a 0 \<le> Znth k a 0"
  proof -
    have LO: "0 \<le> i \<and> i \<le> i" using I by simp
    have HI: "i < j \<and> j \<le> Zlength a" using IJ J by auto
    show ?thesis using selection_minimum_index[OF LO HI] MIN by blast
  qed
  show ?thesis
  proof (rule selection_minimum_index[THEN iffD2])
    show "0 \<le> i \<and> i \<le> i" using I by simp
    show "i < j+1 \<and> j+1 \<le> Zlength ?b" using IJ J LEN by linarith
    show "\<forall>k. i \<le> k \<and> k < j+1 \<longrightarrow> Znth i ?b 0 \<le> Znth k ?b 0"
    proof (intro allI impI)
      fix k assume K: "i \<le> k \<and> k < j+1"
      have KB: "0 \<le> k" "k < Zlength a" using I J K by linarith+
      show "Znth i ?b 0 \<le> Znth k ?b 0"
      proof (cases "k=i \<or> k=j")
        case True
        then show ?thesis using NI NJ N LESS
          by (auto simp: AT Znth_def replace_Znth_def replace_nth_def)
      next
        case False
        have KI: "nat k \<noteq> nat i" and KJ: "nat k \<noteq> nat j" using False I KB BJ by auto
        have EQ: "Znth k ?b 0 = Znth k a 0" using KI KJ
          by (simp add: Znth_def replace_Znth_def replace_nth_def)
        have "Znth i a 0 \<le> Znth k a 0" using OLD K False by auto
        then show ?thesis using LESS AT EQ by linarith
      qed
    qed
  qed
qed

lemma minimum_extend__selection:
  fixes a :: "int list"
  assumes "0 \<le> i" "i < j" "j < Zlength a"
    "Znth i a 0 \<le> Znth j a 0"
    "selection_minimum (sublist i j a) (Znth i a 0)"
  shows "selection_minimum (sublist i (j+1) a) (Znth i a 0)"
proof -
  have OLD: "\<forall>k. i\<le>k \<and> k<j \<longrightarrow> Znth i a 0 \<le> Znth k a 0"
    using selection_minimum_index[of i i j a] assms by auto
  have NEW: "\<forall>k. i\<le>k \<and> k<j+1 \<longrightarrow> Znth i a 0 \<le> Znth k a 0"
  proof (intro allI impI)
    fix k assume K: "i\<le>k \<and> k<j+1"
    show "Znth i a 0 \<le> Znth k a 0"
      using OLD K assms(4) by (cases "k<j"; auto; linarith)
  qed
  show ?thesis using selection_minimum_index[of i i "j+1" a] assms NEW by auto
qed

lemma cross_extend__selection:
  fixes a :: "int list"
  assumes B: "0\<le>i" "i<n" "n=Zlength a"
    and M: "selection_minimum (sublist i n a) (Znth i a 0)"
    and C: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<n \<longrightarrow> Znth p a 0 \<le> Znth q a 0"
  shows "\<forall>p q. 0\<le>p \<and> p<i+1 \<and> i+1\<le>q \<and> q<n \<longrightarrow> Znth p a 0 \<le> Znth q a 0"
proof -
  have LOWER: "\<forall>k. i\<le>k \<and> k<n \<longrightarrow> Znth i a 0 \<le> Znth k a 0"
    using selection_minimum_index[of i i n a] M B by auto
  show ?thesis
  proof (intro allI impI)
    fix p q assume H: "0\<le>p \<and> p<i+1 \<and> i+1\<le>q \<and> q<n"
    show "Znth p a 0 \<le> Znth q a 0"
      using C LOWER H by (cases "p<i"; auto; presburger)
  qed
qed

lemma prefix_extend__selection:
  fixes a :: "int list"
  assumes B: "0\<le>i" "i<Zlength a"
    and INC: "increasing (sublist 0 i a)"
    and C: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength a \<longrightarrow> Znth p a 0 \<le> Znth q a 0"
  shows "increasing (sublist 0 (i+1) a)"
proof -
  have OLD: "mono_nondec (sublist 0 i a)" using INC mono_nondec_iff_increasing by blast
  have LI: "Zlength (sublist 0 i a)=i" by (rule Zlength_sublist0) (use B in linarith)+
  have LN: "Zlength (sublist 0 (i+1) a)=i+1" by (rule Zlength_sublist0) (use B in linarith)+
  have NEW: "mono_nondec (sublist 0 (i+1) a)"
  proof (unfold mono_nondec_def, intro allI impI)
    fix p q assume H: "0\<le>p" "p\<le>q" "q<Zlength (sublist 0 (i+1) a)"
    have Q: "q<i+1" using H LN by simp
    have EP: "Znth p (sublist 0 (i+1) a) 0=Znth p a 0" using H Q by (simp add: Znth_sublist0)
    have EQ: "Znth q (sublist 0 (i+1) a) 0=Znth q a 0" using H Q by (simp add: Znth_sublist0)
    have PQ: "Znth p a 0 \<le> Znth q a 0"
    proof (cases "q<i")
      case True
      have QB: "q<Zlength (sublist 0 i a)" using True LI by simp
      have ORD: "0\<le>p \<longrightarrow> p\<le>q \<longrightarrow> q<Zlength (sublist 0 i a) \<longrightarrow>
          Znth p (sublist 0 i a) 0 \<le> Znth q (sublist 0 i a) 0"
        using OLD[unfolded mono_nondec_def, THEN spec, of p, THEN spec, of q] .
      have "Znth p (sublist 0 i a) 0 \<le> Znth q (sublist 0 i a) 0"
        by (rule ORD[THEN mp, THEN mp, THEN mp, OF H(1) H(2) QB])
      then show ?thesis using H True by (simp add: Znth_sublist0)
    next
      case False
      have QI: "q=i" using False Q by linarith
      show ?thesis using C H B QI by (cases "p<i"; auto; linarith)
    qed
    show "Znth p (sublist 0 (i+1) a) 0 \<le> Znth q (sublist 0 (i+1) a) 0" using EP EQ PQ by simp
  qed
  show ?thesis using NEW mono_nondec_iff_increasing by blast
qed

lemma swap_cross__selection:
  fixes a :: "int list" and i j :: int
  assumes I: "0 \<le> i" and IJ: "i < j" and J: "j < Zlength a"
    and CROSS: "\<forall>p q. 0 \<le> p \<and> p < i \<and> i \<le> q \<and> q < Zlength a
      \<longrightarrow> Znth p a 0 \<le> Znth q a 0"
  shows "\<forall>p q. 0 \<le> p \<and> p < i \<and> i \<le> q \<and> q < Zlength a
    \<longrightarrow> Znth p (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)) 0
      \<le> Znth q (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)) 0"
proof -
  let ?b = "replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)"
  have AT: "Znth k ?b 0 = (if k = j then Znth i a 0 else if k = i then Znth j a 0 else Znth k a 0)"
    if "0 \<le> k" "k < Zlength a" for k
    using I IJ J that
    by (auto simp: Znth_def replace_Znth_def replace_nth_def Zlength_def nat_eq_iff)
  show ?thesis
  proof (intro allI impI)
    fix p q assume R: "0 \<le> p \<and> p < i \<and> i \<le> q \<and> q < Zlength a"
    have PB: "0 \<le> p" "p < Zlength a" and QB: "0 \<le> q" "q < Zlength a"
      using R I IJ J by linarith+
    have PI: "p \<noteq> i" and PJ: "p \<noteq> j" using R IJ by linarith+
    have LOW: "Znth p a 0 \<le> Znth i a 0" "Znth p a 0 \<le> Znth j a 0"
      "Znth p a 0 \<le> Znth q a 0"
      using CROSS R I IJ J by auto
    show "Znth p ?b 0 \<le> Znth q ?b 0"
      using AT[OF PB] AT[OF QB] PI PJ LOW
      by (cases "q = j"; cases "q = i"; simp)
  qed
qed

end
