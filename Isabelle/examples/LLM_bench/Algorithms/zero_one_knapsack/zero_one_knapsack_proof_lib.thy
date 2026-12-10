theory zero_one_knapsack_proof_lib imports zero_one_knapsack_goal begin

lemma knapsack_written_extension__cell_recurrence:
  assumes N: "0 \<le> n \<and> n \<le> 300" and L: "Zlength vals=n"
    and I: "i \<le> n" and J: "0 \<le> j \<and> j \<le> C"
    and D: "Zlength dp=i*(C+1)+j"
    and P: "KnapsackRowProgress weights vals C dp i j"
    and V: "list_all (\<lambda>x. 0 \<le> x) vals" "list_all (\<lambda>x. x \<le> 10000) vals"
    and B: "list_all (\<lambda>x. 0 \<le> x) dp" "list_all (\<lambda>x. x \<le> 4000000) dp"
    and K: "KnapsackCellCorrect weights vals i j amount"
  shows "KnapsackRowProgress weights vals C (dp@[amount]) i (j+1) \<and>
    list_all (\<lambda>x. 0 \<le> x) (dp@[amount]) \<and>
    list_all (\<lambda>x. x \<le> 4000000) (dp@[amount])"
proof -
  have Q: "0 \<le> Znth k vals 0 \<and> Znth k vals 0 \<le> 10000"
    if R: "0 \<le> k \<and> k<n" for k
  proof -
    have BND: "nat k < length vals" using R L by (simp add: Zlength_def; linarith)
    have MEM: "vals ! nat k \<in> set vals" by (rule nth_mem[OF BND])
    show ?thesis using V MEM BND by (simp add: Positional.Znth_def list_all_iff)
  qed
  have A: "0 \<le> amount \<and> amount \<le> 4000000"
    by (rule KnapsackCellCorrect_value_bound[OF L I N _ K]) (intro allI impI; rule Q; assumption)
  have R: "KnapsackRowProgress weights vals C (dp@[amount]) i (j+1)"
    by (rule KnapsackRowProgress_append_cell_recurrence[OF J P D K])
  show ?thesis using R A B by simp
qed

lemma sep_view__cell_recurrence:
  "m \<in> DerivedNamesSig.sepcon J A B \<Longrightarrow>
   \<exists>a b. J a b m \<and> a \<in> A \<and> b \<in> B"
  by (simp add: DerivedNamesSig.sepcon_def)

lemma sep_reorder__cell_recurrence:
  assumes PR: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J A B) C) D) E =
    DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J D C) A) B) E"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  interpret T: LogicTheoremSig J U by unfold_locales
  have comm: "DerivedNamesSig.sepcon J X Y = DerivedNamesSig.sepcon J Y X" for X Y
    unfolding DerivedNamesSig.sepcon_def by (blast intro: P.join_comm)
  have assoc: "DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J X Y) Z = DerivedNamesSig.sepcon J X (DerivedNamesSig.sepcon J Y Z)" for X Y Z
    using T.isabelle_sepcon_assoc_left_to_right[of X Y Z] T.isabelle_sepcon_assoc_right_to_left[of X Y Z]
    unfolding DerivedNamesSig.derivable1_def by blast
  have left_comm: "DerivedNamesSig.sepcon J X (DerivedNamesSig.sepcon J Y Z) = DerivedNamesSig.sepcon J Y (DerivedNamesSig.sepcon J X Z)" for X Y Z
    by (simp only: assoc[symmetric] comm[of X Y])
  show ?thesis by (simp only: assoc comm left_comm)
qed

lemma sep_comm__cell_recurrence:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A B = DerivedNamesSig.sepcon J B A"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  show ?thesis unfolding DerivedNamesSig.sepcon_def by (blast intro: P.join_comm)
qed

lemma sep_assoc__cell_recurrence:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J A B) C =
    DerivedNamesSig.sepcon J A (DerivedNamesSig.sepcon J B C)"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  interpret L: LogicTheoremSig J U by unfold_locales
  show ?thesis using L.isabelle_sepcon_assoc_left_to_right[of A B C]
    L.isabelle_sepcon_assoc_right_to_left[of A B C]
    unfolding DerivedNamesSig.derivable1_def by blast
qed

lemma sep_left_comm__cell_recurrence:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A (DerivedNamesSig.sepcon J B C) =
    DerivedNamesSig.sepcon J B (DerivedNamesSig.sepcon J A C)"
  by (metis sep_comm__cell_recurrence[OF P] sep_assoc__cell_recurrence[OF P])

lemma sep_pure_left__cell_recurrence:
  assumes "DerivedNamesSig.derivable1 A (DerivedNamesSig.coq_prop P)"
  shows "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J A B) (DerivedNamesSig.coq_prop P)"
  using assms unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    DerivedNamesSig.sepcon_def by blast

lemma sep_pure_right__cell_recurrence:
  assumes "DerivedNamesSig.derivable1 B (DerivedNamesSig.coq_prop P)"
  shows "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J A B) (DerivedNamesSig.coq_prop P)"
  using assms unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    DerivedNamesSig.sepcon_def by blast

lemma pure_member__cell_recurrence:
  "DerivedNamesSig.derivable1 A (DerivedNamesSig.coq_prop P) \<Longrightarrow> m \<in> A \<Longrightarrow> P"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast

lemma equiv_sets__control_and_bounds:
  "DerivedNamesSig.logic_equiv A B \<Longrightarrow> A=B"
  unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def by blast

lemma sep_comm__control_and_bounds:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A B = DerivedNamesSig.sepcon J B A"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  show ?thesis unfolding DerivedNamesSig.sepcon_def by (blast intro: P.join_comm)
qed

lemma sep_assoc__control_and_bounds:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J A B) C =
    DerivedNamesSig.sepcon J A (DerivedNamesSig.sepcon J B C)"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  interpret L: LogicTheoremSig J U by unfold_locales
  show ?thesis using L.isabelle_sepcon_assoc_left_to_right[of A B C]
    L.isabelle_sepcon_assoc_right_to_left[of A B C]
    unfolding DerivedNamesSig.derivable1_def by blast
qed

lemma sep_left_comm__control_and_bounds:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A (DerivedNamesSig.sepcon J B C) =
    DerivedNamesSig.sepcon J B (DerivedNamesSig.sepcon J A C)"
  by (metis sep_comm__control_and_bounds[OF P] sep_assoc__control_and_bounds[OF P])

lemma sep_unit__control_and_bounds:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U) = A"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  show ?thesis
  proof (rule set_eqI)
    fix m
    show "m \<in> DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U) \<longleftrightarrow> m \<in> A"
    proof
      assume "m \<in> DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U)"
      then obtain a u where "J a u m" "a \<in> A" "U u"
        unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
      then show "m \<in> A" using P.unit_spec by blast
    next
      assume M: "m \<in> A"
      obtain u where "U u" "J m u m" using P.unit_join[of m] by blast
      then show "m \<in> DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U)"
        using M unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    qed
  qed
qed

lemma sep_unit_left__control_and_bounds:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J (DerivedNamesSig.emp U) A = A"
  by (metis sep_comm__control_and_bounds[OF P] sep_unit__control_and_bounds[OF P])

lemma frame_first_of_three__control_and_bounds:
  assumes F: "DerivedNamesSig.derivable1 A B"
    and S: "DerivedNamesSig.derivable1 B C"
    and M: "m \<in> DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J A D) E"
  shows "m \<in> DerivedNamesSig.sepcon J (DerivedNamesSig.sepcon J C D) E"
  using F S M unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast

lemma nth_zero_bounds__control_and_bounds:
  fixes xs :: "int list" and k :: int
  assumes lo: "list_all ((\<le>) 0) xs" and hi: "list_all ((\<ge>) b) xs"
    and b: "0 \<le> b"
  shows "0 \<le> Positional.Znth k xs 0 \<and> Positional.Znth k xs 0 \<le> b"
proof (cases "nat k < length xs")
  case True
  then have "xs ! nat k \<in> set xs" by simp
  with lo hi have "0 \<le> xs ! nat k \<and> xs ! nat k \<le> b"
    by (simp add: list_all_iff)
  with True show ?thesis by (simp add: Positional.Znth_def)
next
  case False
  with b show ?thesis by (simp add: Positional.Znth_def)
qed

lemma nth_zero_nonnegative__control_and_bounds:
  fixes xs :: "int list" and k :: int
  assumes "list_all ((\<le>) a) xs" "0 \<le> a"
  shows "0 \<le> Positional.Znth k xs 0"
proof (cases "nat k < length xs")
  case True
  then have "xs ! nat k \<in> set xs" by simp
  with assms have "0 \<le> xs ! nat k" by (auto simp: list_all_iff)
  with True show ?thesis by (simp add: Positional.Znth_def)
next
  case False
  then show ?thesis by (simp add: Positional.Znth_def)
qed

lemma knapsack_flat_index_bounds__control_and_bounds:
  fixes C n i j :: int
  assumes "0 \<le> C" "i \<le> n" "j \<le> C"
  shows "i*(C+1)+j < (n+1)*(C+1)"
proof -
  have "i*(C+1) \<le> n*(C+1)"
    using mult_right_mono[OF assms(2), of "C+1"] assms(1) by simp
  with assms(3) show ?thesis by (simp add: algebra_simps; linarith)
qed

lemma sep_emp__control_and_bounds:
  assumes P: "PrimitiveRuleSig J U"
  shows "DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U) = A"
proof -
  interpret P: PrimitiveRuleSig J U by fact
  show ?thesis
  proof (rule set_eqI)
    fix m
    show "m \<in> DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U) \<longleftrightarrow> m \<in> A"
    proof
      assume "m \<in> DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U)"
      then obtain a u where j: "J a u m" and a: "a\<in>A" and u: "U u"
        unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
      show "m\<in>A" using P.unit_spec[OF u j] a by simp
    next
      assume a: "m\<in>A"
      obtain u where u: "U u" and j: "J m u m" using P.unit_join[of m] by blast
      show "m \<in> DerivedNamesSig.sepcon J A (DerivedNamesSig.emp U)"
        using a u j unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def by blast
    qed
  qed
qed
end
