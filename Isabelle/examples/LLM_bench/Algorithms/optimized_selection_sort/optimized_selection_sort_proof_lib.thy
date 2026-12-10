theory optimized_selection_sort_proof_lib imports optimized_selection_sort_goal begin

lemma minimum_extend_new__selection:
  fixes xs :: "int list" and i j k :: int
  assumes B: "0 <= i" "i <= k" "k < j" "j < Zlength xs"
    and M: "selection_minimum (sublist i j xs) (Znth k xs 0)"
    and LT: "Znth j xs 0 < Znth k xs 0"
  shows "selection_minimum (sublist i (j+1) xs) (Znth j xs 0)"
proof -
  have LO: "0 <= i \<and> i <= k" using B by auto
  have HI: "k < j \<and> j <= Zlength xs" using B by auto
  have EQ: "selection_minimum (sublist i j xs) (Znth k xs 0) \<longleftrightarrow>
    (\<forall>t. i <= t \<and> t < j \<longrightarrow> Znth k xs 0 <= Znth t xs 0)"
    by (rule selection_minimum_index[OF LO HI])
  have OLD: "\<forall>t. i <= t \<and> t < j \<longrightarrow> Znth k xs 0 <= Znth t xs 0"
    using EQ M by blast
  have NEW: "\<forall>t. i <= t \<and> t < j+1 \<longrightarrow> Znth j xs 0 <= Znth t xs 0"
  proof (intro allI impI)
    fix t assume T: "i <= t \<and> t < j+1"
    show "Znth j xs 0 <= Znth t xs 0"
    proof (cases "t < j")
      case True
      have "Znth k xs 0 <= Znth t xs 0" using OLD T True by blast
      then show ?thesis using LT by linarith
    next
      case False
      have "t=j" using T False by linarith
      then show ?thesis by simp
    qed
  qed
  have LO2: "0 <= i \<and> i <= j" using B by auto
  have HI2: "j < j+1 \<and> j+1 <= Zlength xs" using B by auto
  show ?thesis using selection_minimum_index[OF LO2 HI2] NEW by blast
qed

lemma minimum_extend_keep__selection:
  fixes xs :: "int list" and i j k :: int
  assumes B: "0 <= i" "i <= k" "k < j" "j < Zlength xs"
    and M: "selection_minimum (sublist i j xs) (Znth k xs 0)"
    and LE: "Znth k xs 0 <= Znth j xs 0"
  shows "selection_minimum (sublist i (j+1) xs) (Znth k xs 0)"
proof -
  have LO: "0 <= i \<and> i <= k" using B by auto
  have HI: "k < j \<and> j <= Zlength xs" using B by auto
  have EQ: "selection_minimum (sublist i j xs) (Znth k xs 0) \<longleftrightarrow>
    (\<forall>t. i <= t \<and> t < j \<longrightarrow> Znth k xs 0 <= Znth t xs 0)"
    by (rule selection_minimum_index[OF LO HI])
  have OLD: "\<forall>t. i <= t \<and> t < j \<longrightarrow> Znth k xs 0 <= Znth t xs 0"
    using EQ M by blast
  have NEW: "\<forall>t. i <= t \<and> t < j+1 \<longrightarrow> Znth k xs 0 <= Znth t xs 0"
  proof (intro allI impI)
    fix t assume T: "i <= t \<and> t < j+1"
    show "Znth k xs 0 <= Znth t xs 0"
    proof (cases "t < j")
      case True then show ?thesis using OLD T by blast
    next
      case False
      have "t=j" using T False by linarith
      then show ?thesis using LE by simp
    qed
  qed
  have HI2: "k < j+1 \<and> j+1 <= Zlength xs" using B by auto
  show ?thesis using selection_minimum_index[OF LO HI2] NEW by blast
qed

lemma prefix_index__selection:
  fixes xs :: "int list"
  assumes B: "0 \<le> t" "t \<le> Zlength xs"
  shows "increasing (sublist 0 t xs) \<longleftrightarrow>
    (\<forall>p q. 0\<le>p \<longrightarrow> p\<le>q \<longrightarrow> q<t \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0)"
proof -
  have L: "Zlength (sublist 0 t xs) = t" by (rule Zlength_sublist0[OF B])
  have A: "Znth p (sublist 0 t xs) 0 = Znth p xs 0" if "0\<le>p" "p<t" for p
    using B that by (subst Znth_sublist) auto
  show ?thesis
  proof
    assume INC: "increasing (sublist 0 t xs)"
    have M: "mono_nondec (sublist 0 t xs)" using INC mono_nondec_iff_increasing by blast
    show "\<forall>p q. 0\<le>p \<longrightarrow> p\<le>q \<longrightarrow> q<t \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    proof (intro allI impI)
      fix p q assume P: "0\<le>p" and PQ: "p\<le>q" and Q: "q<t"
      have Q0: "0\<le>q" and PT: "p<t" using P PQ Q by linarith+
      have QL: "q<Zlength (sublist 0 t xs)" using L Q by simp
      have H: "Znth p (sublist 0 t xs) 0 \<le> Znth q (sublist 0 t xs) 0"
        by (rule M[unfolded mono_nondec_def, rule_format, OF P PQ QL])
      show "Znth p xs 0 \<le> Znth q xs 0" using H A[OF P PT] A[OF Q0 Q] by simp
    qed
  next
    assume O: "\<forall>p q. 0\<le>p \<longrightarrow> p\<le>q \<longrightarrow> q<t \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    show "increasing (sublist 0 t xs)"
    proof (rule mono_nondec_iff_increasing[THEN iffD1], unfold mono_nondec_def, intro allI impI)
      fix p q assume P: "0\<le>p" and PQ: "p\<le>q" and QL: "q<Zlength (sublist 0 t xs)"
      have Q: "q<t" using QL L by simp
      have Q0: "0\<le>q" and PT: "p<t" using P PQ Q by linarith+
      have H: "Znth p xs 0 \<le> Znth q xs 0" by (rule O[rule_format, OF P PQ Q])
      show "Znth p (sublist 0 t xs) 0 \<le> Znth q (sublist 0 t xs) 0" using H A[OF P PT] A[OF Q0 Q] by simp
    qed
  qed
qed

lemma update_index__selection:
  assumes "0\<le>p" "p<Zlength xs" "0\<le>k"
  shows "Znth p (replace_Znth k v xs) d = (if p=k then v else Znth p xs d)"
  using assms by (auto simp: Znth_def replace_Znth_def replace_nth_def Zlength_def nat_eq_iff)

lemma selection_swap_step__selection:
  fixes xs :: "int list"
  assumes B: "0\<le>i" "i<k" "k<Zlength xs"
    and INC: "increasing (sublist 0 i xs)"
    and PART: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    and MIN: "selection_minimum (sublist i (Zlength xs) xs) (Znth k xs 0)"
  defines "ys \<equiv> replace_Znth k (Znth i xs 0) (replace_Znth i (Znth k xs 0) xs)"
  shows "mset ys = mset xs \<and> increasing (sublist 0 (i+1) ys) \<and>
    (\<forall>p q. 0\<le>p \<and> p<i+1 \<and> i+1\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p ys 0 \<le> Znth q ys 0)"
proof -
  have LEN: "Zlength ys = Zlength xs" unfolding ys_def by (simp only: Zlength_replace_Znth)
  have AT: "Znth p ys 0 = (if p=k then Znth i xs 0 else if p=i then Znth k xs 0 else Znth p xs 0)"
    if "0\<le>p" "p<Zlength xs" for p
    unfolding ys_def using B that by (simp only: Zlength_replace_Znth update_index__selection; simp)
  have LOW: "\<forall>q. i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth k xs 0 \<le> Znth q xs 0"
    using selection_minimum_index[of i k "Zlength xs" xs] B MIN by auto
  have OLD: "\<forall>p q. 0\<le>p \<longrightarrow> p\<le>q \<longrightarrow> q<i \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    using prefix_index__selection[of i xs] B INC by auto
  have SORT: "increasing (sublist 0 (i+1) ys)"
    apply (subst prefix_index__selection)
    using B apply linarith
    using B LEN apply linarith
    apply (intro allI impI)
    subgoal for p q using B OLD PART AT[of p] AT[of q] by (cases "q=i"; cases "p=i"; auto; presburger)
    done
  have NEW: "\<forall>p q. 0\<le>p \<and> p<i+1 \<and> i+1\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p ys 0 \<le> Znth q ys 0"
    apply (intro allI impI)
    subgoal for p q using B PART LOW AT[of p] AT[of q]
      by (cases "p=i"; cases "q=k"; auto; presburger)
    done
  have NB: "nat i < length xs" "nat k < length xs" "nat i \<noteq> nat k" using B by (auto simp: Zlength_def)
  have MS: "mset ys = mset xs"
    unfolding ys_def replace_Znth_def replace_nth_def Znth_def
    using B NB by (simp add: Zlength_def mset_swap)
  show ?thesis using MS SORT NEW by blast
qed

lemma selection_stay_step__selection:
  fixes xs :: "int list"
  assumes B: "0\<le>i" "i<Zlength xs"
    and INC: "increasing (sublist 0 i xs)"
    and PART: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    and MIN: "selection_minimum (sublist i (Zlength xs) xs) (Znth i xs 0)"
  shows "increasing (sublist 0 (i+1) xs) \<and>
    (\<forall>p q. 0\<le>p \<and> p<i+1 \<and> i+1\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0)"
proof -
  have LOW: "\<forall>q. i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth i xs 0 \<le> Znth q xs 0"
    using selection_minimum_index[of i i "Zlength xs" xs] B MIN by auto
  have OLD: "\<forall>p q. 0\<le>p \<longrightarrow> p\<le>q \<longrightarrow> q<i \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    using prefix_index__selection[of i xs] B INC by auto
  have S: "increasing (sublist 0 (i+1) xs)"
    apply (subst prefix_index__selection)
    using B apply linarith
    using B apply linarith
    apply (intro allI impI)
    subgoal for p q using B OLD PART by (cases "q=i"; cases "p=i"; auto; presburger)
    done
  have N: "\<forall>p q. 0\<le>p \<and> p<i+1 \<and> i+1\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    apply (intro allI impI)
    subgoal for p q using B LOW PART by (cases "p=i"; auto; presburger)
    done
  show ?thesis using S N by blast
qed

lemma indexed_full_order__selection:
  fixes xs :: "int list" and i :: int
  assumes LO: "0 \<le> i" and HI: "i \<le> Zlength xs"
    and LAST: "Zlength xs \<le> i+1"
    and PREFIX: "ListLib.increasing (sublist 0 i xs)"
    and CROSS: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
  shows "ListLib.increasing xs"
proof -
  have LEN: "Zlength (sublist 0 i xs) = i"
    using Zlength_sublist[of 0 i xs] LO HI by simp
  have AT: "Znth p (sublist 0 i xs) 0 = Znth p xs 0" if "0\<le>p" "p<i" for p
  proof -
    have "Znth p (sublist 0 i xs) 0 = Znth (p+0) xs 0"
      by (rule Znth_sublist) (use LO LEN that in auto)
    then show ?thesis by simp
  qed
  have PRE: "mono_nondec (sublist 0 i xs)"
    using PREFIX mono_nondec_iff_increasing by blast
  show ?thesis
  unfolding mono_nondec_iff_increasing[symmetric] mono_nondec_def
  proof (intro allI impI)
    fix p q :: int
    assume P: "0\<le>p" and PQ: "p\<le>q" and Q: "q<Zlength xs"
    show "Znth p xs 0 \<le> Znth q xs 0"
    proof (cases "p=q")
      case True then show ?thesis by simp
    next
      case False
      have LT: "p<q" using PQ False by linarith
      show ?thesis
      proof (cases "q<i")
        case True
        have B: "0\<le>q" "p<i" using P LT True by linarith+
        note PR0 = PRE[unfolded mono_nondec_def]
        note PR1 = spec[OF PR0, of p]
        note PR2 = spec[OF PR1, of q]
        have "Znth p (sublist 0 i xs) 0 \<le> Znth q (sublist 0 i xs) 0"
          using PR2 P PQ True LEN by simp
        then show ?thesis using AT[OF P B(2)] AT[OF B(1) True] by simp
      next
        case False
        have PI: "p<i" using LAST Q LT by linarith
        note CR1 = spec[OF CROSS, of p]
        note CR2 = spec[OF CR1, of q]
        show ?thesis using CR2 PI P Q False by simp
      qed
    qed
  qed
qed
end
