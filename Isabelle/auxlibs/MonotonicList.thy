theory MonotonicList
  imports MonotonicList_Support
begin

definition mono_inc :: "int list \<Rightarrow> bool" where
  "mono_inc l \<longleftrightarrow> (\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength l \<longrightarrow> Znth i l 0 < Znth j l 0)"

definition mono_nondec :: "int list \<Rightarrow> bool" where
  "mono_nondec l \<longleftrightarrow> (\<forall>i j. 0 \<le> i \<longrightarrow> i \<le> j \<longrightarrow> j < Zlength l \<longrightarrow> Znth i l 0 \<le> Znth j l 0)"

definition mono_dec :: "int list \<Rightarrow> bool" where
  "mono_dec l \<longleftrightarrow> (\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength l \<longrightarrow> Znth i l 0 > Znth j l 0)"

definition mono_noninc :: "int list \<Rightarrow> bool" where
  "mono_noninc l \<longleftrightarrow> (\<forall>i j. 0 \<le> i \<longrightarrow> i \<le> j \<longrightarrow> j < Zlength l \<longrightarrow> Znth i l 0 \<ge> Znth j l 0)"

lemma Forall_Znth:
  "list_all P l \<longleftrightarrow> (\<forall>i. 0 \<le> i \<and> i < Zlength l \<longrightarrow> P (Znth i l d))"
  by (rule monotonic_support_all)

lemma adj_pairs_weak:
  fixes R :: "int \<Rightarrow> int \<Rightarrow> bool"
  assumes Rrefl: "\<And>x. R x x"
    and Rtrans: "\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
    and adj: "\<And>i. 0 \<le> i \<Longrightarrow> i+1 < Zlength l \<Longrightarrow> R (Znth i l 0) (Znth (i+1) l 0)"
    and bounds: "0 \<le> i" "i \<le> j" "j < Zlength l"
  shows "R (Znth i l 0) (Znth j l 0)"
proof -
  have a: "\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength l \<longrightarrow> R (Znth i l 0) (Znth (i+1) l 0)"
    by (intro allI impI; rule adj; assumption)
  have s: "sorted_wrt R l"
    by (rule iffD2[OF monotonic_support_adjacent[where R=R and xs=l, OF Rtrans] a])
  note h = iffD1[OF monotonic_support_weak_index[where R=R and xs=l, OF Rrefl] s]
  show ?thesis by (rule h[rule_format, OF bounds])
qed

lemma adj_pairs_strict:
  fixes R :: "int \<Rightarrow> int \<Rightarrow> bool"
  assumes Rtrans: "\<And>x y z. R x y \<Longrightarrow> R y z \<Longrightarrow> R x z"
    and adj: "\<And>i. 0 \<le> i \<Longrightarrow> i+1 < Zlength l \<Longrightarrow> R (Znth i l 0) (Znth (i+1) l 0)"
    and bounds: "0 \<le> i" "i < j" "j < Zlength l"
  shows "R (Znth i l 0) (Znth j l 0)"
proof -
  have a: "\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength l \<longrightarrow> R (Znth i l 0) (Znth (i+1) l 0)"
    by (intro allI impI; rule adj; assumption)
  have s: "sorted_wrt R l"
    by (rule iffD2[OF monotonic_support_adjacent[where R=R and xs=l, OF Rtrans] a])
  note h = iffD1[OF monotonic_support_index[where R=R and xs=l] s]
  show ?thesis by (rule h[rule_format, OF bounds])
qed

lemma mono_inc_nil: "mono_inc []"
  unfolding mono_inc_def monotonic_support_index[symmetric] by simp
lemma mono_nondec_nil: "mono_nondec []"
  unfolding mono_nondec_def monotonic_support_le_index[symmetric] by simp
lemma mono_dec_nil: "mono_dec []"
  unfolding mono_dec_def monotonic_support_gt_index[symmetric] by simp
lemma mono_noninc_nil: "mono_noninc []"
  unfolding mono_noninc_def monotonic_support_ge_index[symmetric] by simp

lemma mono_inc_single: "mono_inc [x]"
  unfolding mono_inc_def monotonic_support_index[symmetric] by simp
lemma mono_nondec_single: "mono_nondec [x]"
  unfolding mono_nondec_def monotonic_support_le_index[symmetric] by simp
lemma mono_dec_single: "mono_dec [x]"
  unfolding mono_dec_def monotonic_support_gt_index[symmetric] by simp
lemma mono_noninc_single: "mono_noninc [x]"
  unfolding mono_noninc_def monotonic_support_ge_index[symmetric] by simp

lemma mono_inc_nondec: "mono_inc l \<Longrightarrow> mono_nondec l"
  unfolding mono_inc_def mono_nondec_def by (metis less_le_not_le order_eq_iff)

lemma mono_dec_noninc: "mono_dec l \<Longrightarrow> mono_noninc l"
  unfolding mono_dec_def mono_noninc_def by (metis less_le_not_le order_eq_iff)

lemma mono_nondec_cons:
  "mono_nondec (x#l) \<longleftrightarrow> list_all (\<lambda>y. x \<le> y) l \<and> mono_nondec l"
  unfolding mono_nondec_def monotonic_support_le_index[symmetric]
  by (simp add: list_all_iff)

lemma mono_noninc_cons:
  "mono_noninc (x#l) \<longleftrightarrow> list_all (\<lambda>y. y \<le> x) l \<and> mono_noninc l"
  unfolding mono_noninc_def monotonic_support_ge_index[symmetric]
  by (simp add: list_all_iff)

lemma mono_inc_cons:
  "mono_inc (x#l) \<longleftrightarrow> list_all (\<lambda>y. x < y) l \<and> mono_inc l"
  unfolding mono_inc_def monotonic_support_index[symmetric] by (simp add: list_all_iff)

lemma mono_dec_cons:
  "mono_dec (x#l) \<longleftrightarrow> list_all (\<lambda>y. y < x) l \<and> mono_dec l"
  unfolding mono_dec_def monotonic_support_gt_index[symmetric] by (simp add: list_all_iff)

lemma mono_nondec_iff_adjacent:
  "mono_nondec l \<longleftrightarrow> (\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength l \<longrightarrow> Znth i l 0 \<le> Znth (i+1) l 0)"
  unfolding mono_nondec_def monotonic_support_le_index[symmetric]
  by (rule monotonic_support_adjacent; rule order_trans)

lemma mono_noninc_iff_adjacent:
  "mono_noninc l \<longleftrightarrow> (\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength l \<longrightarrow> Znth i l 0 \<ge> Znth (i+1) l 0)"
  unfolding mono_noninc_def monotonic_support_ge_index[symmetric]
  by (rule monotonic_support_adjacent; erule (1) order_trans[rotated])

lemma mono_inc_iff_adjacent:
  "mono_inc l \<longleftrightarrow> (\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength l \<longrightarrow> Znth i l 0 < Znth (i+1) l 0)"
  unfolding mono_inc_def monotonic_support_index[symmetric]
  by (rule monotonic_support_adjacent; rule less_trans)

lemma mono_dec_iff_adjacent:
  "mono_dec l \<longleftrightarrow> (\<forall>i. 0 \<le> i \<longrightarrow> i+1 < Zlength l \<longrightarrow> Znth i l 0 > Znth (i+1) l 0)"
  unfolding mono_dec_def monotonic_support_gt_index[symmetric]
  by (rule monotonic_support_adjacent; erule (1) less_trans[rotated])

lemma mono_nondec_iff_increasing: "mono_nondec l \<longleftrightarrow> increasing l"
  unfolding mono_nondec_def monotonic_support_le_index[symmetric]
  by (simp add: monotonic_support_increasing)

inductive mono_chain :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> int list \<Rightarrow> bool" for R where
  mono_chain_nil: "mono_chain R []"
| mono_chain_cons: "mono_chain R l \<Longrightarrow> list_all (R x) l \<Longrightarrow> mono_chain R (x#l)"

lemma mono_chain_cons_iff:
  "mono_chain R (x#l) \<longleftrightarrow> list_all (R x) l \<and> mono_chain R l"
  by (auto intro: mono_chain.intros elim: mono_chain.cases)

lemma mono_chain_iff_index:
  "mono_chain R l \<longleftrightarrow> (\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength l \<longrightarrow> R (Znth i l 0) (Znth j l 0))"
  unfolding monotonic_support_index[symmetric]
  by (induction l) (auto simp: mono_chain_cons_iff list_all_iff intro: mono_chain_nil elim: mono_chain.cases)

lemma mono_chain_app:
  "mono_chain R (l1@l2) \<longleftrightarrow> mono_chain R l1 \<and> mono_chain R l2 \<and>
    (\<forall>a b. a \<in> set l1 \<longrightarrow> b \<in> set l2 \<longrightarrow> R a b)"
  unfolding mono_chain_iff_index monotonic_support_index[symmetric]
  by (auto simp: sorted_wrt_append)

lemma increasing_iff_chain: "increasing l \<longleftrightarrow> mono_chain (\<le>) l"
  unfolding mono_chain_iff_index monotonic_support_index[symmetric]
  by (rule monotonic_support_increasing)

lemma increasing_app:
  "increasing (l1@l2) \<longleftrightarrow> increasing l1 \<and> increasing l2 \<and>
    (\<forall>a b. a \<in> set l1 \<longrightarrow> b \<in> set l2 \<longrightarrow> a \<le> b)"
  unfolding increasing_iff_chain by (rule mono_chain_app)

lemma decreasing_iff_chain: "decreasing l \<longleftrightarrow> mono_chain (\<lambda>x y. y \<le> x) l"
  unfolding mono_chain_iff_index
    monotonic_support_index[where R="\<lambda>x y::int. y \<le> x", symmetric]
  by (rule monotonic_support_decreasing)

lemma decreasing_app:
  "decreasing (l1@l2) \<longleftrightarrow> decreasing l1 \<and> decreasing l2 \<and>
    (\<forall>a b. a \<in> set l1 \<longrightarrow> b \<in> set l2 \<longrightarrow> a \<ge> b)"
  unfolding decreasing_iff_chain by (rule mono_chain_app)

lemma strict_decreasing_iff_chain: "strict_decreasing l \<longleftrightarrow> mono_chain (\<lambda>x y. y < x) l"
  unfolding mono_chain_iff_index monotonic_support_gt_index[symmetric]
  by (rule monotonic_support_strict_decreasing)

lemma strict_decreasing_app:
  "strict_decreasing (l1@l2) \<longleftrightarrow> strict_decreasing l1 \<and> strict_decreasing l2 \<and>
    (\<forall>a b. a \<in> set l1 \<longrightarrow> b \<in> set l2 \<longrightarrow> a > b)"
  unfolding strict_decreasing_iff_chain by (rule mono_chain_app)

lemma mono_dec_iff_strict_decreasing: "mono_dec l \<longleftrightarrow> strict_decreasing l"
  unfolding mono_dec_def monotonic_support_gt_index[symmetric]
  by (rule monotonic_support_strict_decreasing[symmetric])

lemma weak_iff_strict_index:
  fixes R :: "int \<Rightarrow> int \<Rightarrow> bool"
  assumes "\<And>x. R x x"
  shows "(\<forall>i j. 0 \<le> i \<longrightarrow> i \<le> j \<longrightarrow> j < Zlength l \<longrightarrow> R (Znth i l 0) (Znth j l 0)) \<longleftrightarrow>
    (\<forall>i j. 0 \<le> i \<longrightarrow> i < j \<longrightarrow> j < Zlength l \<longrightarrow> R (Znth i l 0) (Znth j l 0))"
  by (rule HOL.trans[OF monotonic_support_weak_index[where R=R and xs=l, OF assms, symmetric]
    monotonic_support_index[where R=R and xs=l]])

lemma mono_noninc_iff_decreasing: "mono_noninc l \<longleftrightarrow> decreasing l"
  unfolding mono_noninc_def monotonic_support_ge_index[symmetric]
  by (rule monotonic_support_decreasing[symmetric])

inductive mono_inc_ind :: "int list \<Rightarrow> bool" where
  mono_inc_ind_nil: "mono_inc_ind []"
| mono_inc_ind_cons: "mono_inc_ind l \<Longrightarrow> list_all (\<lambda>y. x < y) l \<Longrightarrow> mono_inc_ind (x#l)"

lemma mono_inc_ind_iff_chain: "mono_inc_ind l \<longleftrightarrow> mono_chain (<) l"
  by (induction l) (auto simp: mono_chain_cons_iff intro: mono_inc_ind.intros mono_chain_nil elim: mono_inc_ind.cases)

lemma mono_inc_ind_app:
  "mono_inc_ind (l1@l2) \<longleftrightarrow> mono_inc_ind l1 \<and> mono_inc_ind l2 \<and>
    (\<forall>a b. a \<in> set l1 \<longrightarrow> b \<in> set l2 \<longrightarrow> a < b)"
  unfolding mono_inc_ind_iff_chain by (rule mono_chain_app)

lemma mono_inc_iff_ind: "mono_inc l \<longleftrightarrow> mono_inc_ind l"
  by (simp add: mono_inc_def mono_inc_ind_iff_chain mono_chain_iff_index)

inductive mono_dec_ind :: "int list \<Rightarrow> bool" where
  mono_dec_ind_nil: "mono_dec_ind []"
| mono_dec_ind_cons: "mono_dec_ind l \<Longrightarrow> list_all (\<lambda>y. x > y) l \<Longrightarrow> mono_dec_ind (x#l)"

lemma mono_dec_ind_iff_chain: "mono_dec_ind l \<longleftrightarrow> mono_chain (\<lambda>x y. y < x) l"
  by (induction l) (auto simp: mono_chain_cons_iff intro: mono_dec_ind.intros mono_chain_nil elim: mono_dec_ind.cases)

lemma mono_dec_ind_app:
  "mono_dec_ind (l1@l2) \<longleftrightarrow> mono_dec_ind l1 \<and> mono_dec_ind l2 \<and>
    (\<forall>a b. a \<in> set l1 \<longrightarrow> b \<in> set l2 \<longrightarrow> a > b)"
  unfolding mono_dec_ind_iff_chain by (rule mono_chain_app)

lemma mono_dec_iff_ind: "mono_dec l \<longleftrightarrow> mono_dec_ind l"
  by (simp add: mono_dec_def mono_dec_ind_iff_chain mono_chain_iff_index)

inductive mono_noninc_ind :: "int list \<Rightarrow> bool" where
  mono_noninc_ind_nil: "mono_noninc_ind []"
| mono_noninc_ind_cons: "mono_noninc_ind l \<Longrightarrow> list_all (\<lambda>y. x \<ge> y) l \<Longrightarrow> mono_noninc_ind (x#l)"

lemma mono_noninc_ind_iff_chain: "mono_noninc_ind l \<longleftrightarrow> mono_chain (\<lambda>x y. y \<le> x) l"
  by (induction l) (auto simp: mono_chain_cons_iff intro: mono_noninc_ind.intros mono_chain_nil elim: mono_noninc_ind.cases)

lemma mono_noninc_ind_app:
  "mono_noninc_ind (l1@l2) \<longleftrightarrow> mono_noninc_ind l1 \<and> mono_noninc_ind l2 \<and>
    (\<forall>a b. a \<in> set l1 \<longrightarrow> b \<in> set l2 \<longrightarrow> a \<ge> b)"
  unfolding mono_noninc_ind_iff_chain by (rule mono_chain_app)

lemma mono_noninc_iff_ind: "mono_noninc l \<longleftrightarrow> mono_noninc_ind l"
  unfolding mono_noninc_ind_iff_chain mono_chain_iff_index mono_noninc_def
  by (rule weak_iff_strict_index[where R="\<lambda>x y::int. y \<le> x"]; rule order_refl)

end
