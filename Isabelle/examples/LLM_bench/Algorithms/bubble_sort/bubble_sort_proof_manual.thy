theory bubble_sort_proof_manual
  imports bubble_sort_goal bubble_sort_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: bubble_sort_goal.bubble_sort_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_sortArray_return_wit_1_split_goal_1: "vc.sortArray_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix l :: "int list" and n :: int and p s r :: "int list" and i :: int
  assume exit: "i \<ge> n - 1" and pos: "1 \<le> n" and cap: "n \<le> 50000"
    and r: "r = p @ s" and n: "n = Zlength l" and i: "i = Zlength s"
    and nonneg: "0 \<le> i" and lt: "i < n" and ppos: "1 \<le> Zlength p"
    and perm: "(\<lambda>xs ys. mset xs = mset ys) l r"
    and sorted: "ListLib.increasing s"
    and cross: "bubble_sort_lib.prefix_suffix_sorted p s"
  have len: "length l = length r" using perm by (rule mset_eq_length)
  have nsplit: "n = int (length p) + int (length s)"
    using len n r unfolding Zlength_def by simp
  have "int (length p) = 1" using nsplit exit lt i unfolding Zlength_def by linarith
  then have plen: "length p = 1" by simp
  obtain x where p: "p = [x]" using plen by (cases p; simp)
  have lb: "ListLib.lowerbound x s"
    using cross unfolding p bubble_sort_lib.prefix_suffix_sorted_def by simp
  show "ListLib.increasing r"
    unfolding r p using bubble_sort_lib.increasing_cons_local[OF lb sorted] by simp
qed

lemma proof_of_sortArray_return_wit_2_split_goal_1: "vc.sortArray_return_wit_2_split_goal_1"
  proof (intro allI impI)
  fix l :: "int list" and n :: int
  assume small: "n \<le> 1" and len: "Zlength l = n"
    and pos: "1 \<le> n" and cap: "n \<le> 50000"
  have "Zlength l = 1" using small len pos by linarith
  then have "length l = 1" unfolding Zlength_def by simp
  then obtain x where "l = [x]" by (cases l; simp)
  then show "ListLib.increasing l" by simp
qed

lemma proof_of_sortArray_return_wit_2_split_goal_2: "vc.sortArray_return_wit_2_split_goal_2"
  by simp

lemma proof_of_sortArray_entail_wit_1 [bubble_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l a n r
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for h
      apply (simp only: DerivedNamesSig.exp_def mem_Collect_eq)
      apply (rule exI[where x=l], rule exI[where x="[]"], rule exI[where x=l])
      using H
      by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.sepcon_def Zlength_def prefix_suffix_sorted_def
          intro: FunAssertion.SL.join_comm)
    done
  done

lemma proof_of_sortArray_entail_wit_2 [bubble_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises P for l a n r p s whole i
  proof -
    obtain k t where K: "p = k # t"
      using P(9) by (cases p) (auto simp: Zlength_def)
    have LEN: "Zlength l = Zlength whole"
      using P(10) by (metis Zlength_def mset_eq_length)
    have ACTIVE: "n - i = Zlength (k # t)"
      using P(4,5,6) LEN K by (simp add: Zlength_def)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises H for h
        apply (simp only: DerivedNamesSig.exp_def mem_Collect_eq)
        apply (rule exI[where x="[]"], rule exI[where x=t], rule exI[where x=whole],
          rule exI[where x=s], rule exI[where x=k])
        using P H K ACTIVE
        by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            Zlength_def prefix_suffix_sorted_def)
      done
  qed
  done

lemma proof_of_sortArray_entail_wit_3_1 [bubble_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_3_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l a n r p q v s k i j
  proof -
    assume H: "Znth j v 0 > Znth (j+1) v 0" "j+1 < n-i"
      "1 \<le> n" "n \<le> 50000" "v = (p@k#q)@s" "n = Zlength l"
      "i = Zlength s" "0 \<le> i" "i<n" "i<n-1" "j=Zlength p"
      "0 \<le> j" "j+1 \<le> n-i" "n-i=Zlength (p@k#q)"
      "mset l = mset v" "ListLib.increasing s"
      "prefix_suffix_sorted (p@k#q) s" "prefix_suffix_sorted p [k]"
    have "q \<noteq> []" using H(2,11,14) by (auto simp: Zlength_def)
    then obtain y t where Q: "q=y#t" by (cases q) auto
    have R: "Znth j v 0 = k" "Znth (j+1) v 0 = y"
      by (simp_all add: H(5,11) Q Zlength_def Znth_def nth_append nat_add_distrib)
    have Y: "y \<le> k" using H(1) R by linarith
    have W: "replace_Znth (j+1) (Znth j v 0) (replace_Znth j (Znth (j+1) v 0) v) = (p@y#k#t)@s"
      by (simp add: R H(5,11) Q Zlength_def Znth_def nth_append replace_Znth_def replace_nth_def list_update_append nat_add_distrib)
    have B: "prefix_suffix_sorted (p@[y]) [k]"
      by (rule prefix_suffix_sorted_snoc_singleton_local[OF H(18) Y])
    have M: "mset (p@k#q) = mset ((p@[y])@k#t)"
      by (simp add: Q add_ac)
    have P: "prefix_suffix_sorted ((p@[y])@k#t) s"
      by (rule prefix_suffix_sorted_prefix_perm_local[OF M H(17)])
    have L: "j+1+1 \<le> n-i" using H(2) by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: W)
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x="p@[y]"])
      apply (rule exI[where x=t])
      apply (rule exI[where x="(p@y#k#t)@s"])
      apply (rule exI[where x=s])
      apply (rule exI[where x=k])
      using H B P L W Q
      by (auto simp: Zlength_def append_assoc add_ac DerivedNamesSig.sepcon_def
          dest: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_sortArray_entail_wit_3_2 [bubble_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_3_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l a n r p q v s k i j
  proof -
    assume H: "Znth j v 0 \<le> Znth (j+1) v 0" "j+1 < n-i"
      "1 \<le> n" "n \<le> 50000" "v = (p@k#q)@s" "n = Zlength l"
      "i = Zlength s" "0 \<le> i" "i<n" "i<n-1" "j=Zlength p"
      "0 \<le> j" "j+1 \<le> n-i" "n-i=Zlength (p@k#q)"
      "mset l = mset v" "ListLib.increasing s"
      "prefix_suffix_sorted (p@k#q) s" "prefix_suffix_sorted p [k]"
    have "q \<noteq> []" using H(2,11,14) by (auto simp: Zlength_def)
    then obtain y t where Q: "q=y#t" by (cases q) auto
    have R: "Znth j v 0 = k" "Znth (j+1) v 0 = y"
      by (simp_all add: H(5,11) Q Zlength_def Znth_def nth_append nat_add_distrib)
    have Y: "k \<le> y" using H(1) R by simp
    have B0: "prefix_suffix_sorted p [y]"
      by (rule prefix_suffix_sorted_singleton_le_local[OF H(18) Y])
    have B: "prefix_suffix_sorted (p@[k]) [y]"
      by (rule prefix_suffix_sorted_snoc_singleton_local[OF B0 Y])
    have L: "j+1+1 \<le> n-i" using H(2) by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x="p@[k]"])
      apply (rule exI[where x=t])
      apply (rule exI[where x=v])
      apply (rule exI[where x=s])
      apply (rule exI[where x=y])
      using H B L Q
      by (auto simp: Zlength_def append_assoc DerivedNamesSig.sepcon_def
          dest: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_sortArray_entail_wit_4 [bubble_sort_goal_vc_proofs]: "vc.sortArray_entail_wit_4"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l p n ret pre mid current suf key i j
  proof -
    have end_index: "j + 1 = n - i" using H(1,12) by linarith
    have len: "Zlength mid = 0"
      using H(10,13) end_index by (simp add: Zlength_def; linarith)
    have mid: "mid = []" using len by (simp add: Zlength_def)
    have current: "current = pre @ (key # suf)" using H(4) mid by simp
    have lower: "lowerbound key suf"
      using H(16) mid unfolding prefix_suffix_sorted_def by simp
    have inc: "increasing (key # suf)"
      by (rule increasing_cons_local[OF lower H(15)])
    have boundary: "prefix_suffix_sorted pre (key # suf)"
    proof (rule prefix_suffix_sorted_extend_suffix_local[OF H(17)])
      show "prefix_suffix_sorted pre suf"
        using H(16) unfolding prefix_suffix_sorted_def by auto
    qed
    have suffix_len: "i + 1 = Zlength (key # suf)"
      using H(6) by (simp add: Zlength_def)
    have pos: "0 \<le> i + 1" using H(7) by linarith
    have bound: "i + 1 < n" using H(9) by linarith
    have prefix_len: "1 \<le> Zlength pre"
      using H(9,10) end_index by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x=pre])
      apply (rule exI[where x="key # suf"])
      apply (rule exI[where x=current])
      using H(2,3,5,14) current suffix_len pos bound prefix_len inc boundary
      by simp
  qed
  done

lemma proof_of_sortArray_return_wit_1 [bubble_sort_goal_vc_proofs]: "vc.sortArray_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for l n p s r i
  proof -
  have result: "ListLib.increasing r"
    by (rule proof_of_sortArray_return_wit_1_split_goal_1
      [rule_format,
       OF P(1) P(2) P(3) P(4) P(5) P(6) P(7) P(8) P(9) P(10) P(11) P(12)])
  show ?thesis
    unfolding
    DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    using result by auto
  qed
  done

lemma proof_of_sortArray_return_wit_2 [bubble_sort_goal_vc_proofs]: "vc.sortArray_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for l n
  proof -
  have sorted: "ListLib.increasing l"
    by (rule proof_of_sortArray_return_wit_2_split_goal_1
      [rule_format,
       OF P(1) P(2) P(3) P(4)])
  have perm: "mset l = mset l"
    by (rule proof_of_sortArray_return_wit_2_split_goal_2
      [rule_format,
       OF P(1) P(2) P(3) P(4)])
  show ?thesis
    unfolding
    DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    using sorted perm by auto
  qed
  done

end

end

