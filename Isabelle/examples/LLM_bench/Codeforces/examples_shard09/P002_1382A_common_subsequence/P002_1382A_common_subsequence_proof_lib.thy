theory P002_1382A_common_subsequence_proof_lib imports P002_1382A_common_subsequence_goal begin

lemma subseq_head__common_subsequence:
  "IndexedElements.is_subsequence (x # xs) ys \<Longrightarrow> x \<in> set ys"
  by (induction ys) auto

lemma singleton_subseq__common_subsequence:
  "x \<in> set ys \<Longrightarrow> IndexedElements.is_subsequence [x] ys"
  by (induction ys) auto

lemma member_index__common_subsequence:
  "x \<in> set (ys::int list) \<Longrightarrow> \<exists>k. 0 \<le> k \<and> k < Positional.Zlength ys \<and> Positional.Znth k ys 0 = x"
proof -
  assume "x \<in> set ys"
  then obtain i where I: "i < length ys" "ys ! i = x" by (auto simp: in_set_conv_nth)
  show ?thesis
    apply (rule exI[where x="int i"])
    using I by (simp add: Positional.Znth_def)
qed

lemma no_common_from_seen__common_subsequence:
  assumes A: "\<forall>k. 0 \<le> k \<and> k < Positional.Zlength a \<longrightarrow> Positional.Znth (Positional.Znth k a 0) (seen::int list) 0 = 1"
    and B: "\<forall>k. 0 \<le> k \<and> k < Positional.Zlength b \<longrightarrow> Positional.Znth (Positional.Znth k b 0) seen 0 = 0"
  shows "\<not> (\<exists>c. CommonNonempty a b c)"
proof
  assume "\<exists>c. CommonNonempty a b c"
  then obtain x xs where C: "IndexedElements.is_subsequence (x#xs) a" "IndexedElements.is_subsequence (x#xs) b"
    unfolding CommonNonempty_def by (metis list.exhaust)
  obtain i where I: "0 \<le> i" "i < Positional.Zlength a" "Positional.Znth i a 0 = x"
    using member_index__common_subsequence[OF subseq_head__common_subsequence[OF C(1)]] by blast
  obtain j where J: "0 \<le> j" "j < Positional.Zlength b" "Positional.Znth j b 0 = x"
    using member_index__common_subsequence[OF subseq_head__common_subsequence[OF C(2)]] by blast
  have "Positional.Znth x seen 0 = 1" using A I by blast
  moreover have "Positional.Znth x seen 0 = 0" using B J by blast
  ultimately show False by simp
qed

lemma singleton_minimum__common_subsequence:
  assumes "0 \<le> i" "i < Positional.Zlength a" "Positional.Znth i a 0 = x"
    "0 \<le> j" "j < Positional.Zlength b" "Positional.Znth j b 0 = x"
  shows "Spec a b (Some [x])"
proof -
  have BI: "nat i < length a"
  proof -
    have "int (nat i) < int (length a)" using assms(1,2) by simp
    then show ?thesis by (simp only: of_nat_less_iff)
  qed
  have BJ: "nat j < length b"
  proof -
    have "int (nat j) < int (length b)" using assms(4,5) by simp
    then show ?thesis by (simp only: of_nat_less_iff)
  qed
  have AX: "a ! nat i = x" using assms(3) BI by (simp add: Positional.Znth_def)
  have BX: "b ! nat j = x" using assms(6) BJ by (simp add: Positional.Znth_def)
  have "x \<in> set a" "x \<in> set b"
    using nth_mem[OF BI] nth_mem[OF BJ] AX BX by metis+
  then have C: "CommonNonempty a b [x]"
    unfolding CommonNonempty_def using singleton_subseq__common_subsequence by auto
  have M: "\<forall>c. CommonNonempty a b c \<longrightarrow> Positional.Zlength [x] \<le> Positional.Zlength c"
    unfolding CommonNonempty_def by (auto simp: neq_Nil_conv)
  show ?thesis unfolding Spec_def MaxMin.min_object_of_subset_def using C M by blast
qed

lemma rotate__common_subsequence:
  fixes j :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes Comm: "\<And>a b c. j a b c \<Longrightarrow> j b a c"
    and Assoc: "\<And>a b ab c abc. j a b ab \<Longrightarrow> j ab c abc \<Longrightarrow> \<exists>bc. j b c bc \<and> j a bc abc"
  shows "DerivedNamesSig.sepcon j
    (DerivedNamesSig.sepcon j A B) C
   \<subseteq> DerivedNamesSig.sepcon j
    (DerivedNamesSig.sepcon j B C) A"
proof (unfold DerivedNamesSig.sepcon_def, intro subsetI)
  fix h
  assume "h \<in> {m. \<exists>x c. j x c m \<and>
    x \<in> {m. \<exists>a b. j a b m \<and> a \<in> A \<and> b \<in> B} \<and> c \<in> C}"
  then obtain x c a b where J: "j x c h"
    "j a b x" and M: "a \<in> A" "b \<in> B" "c \<in> C" by blast
  obtain cb where K: "j b c cb" "j a cb h"
    using Assoc[OF J(2) J(1)] by blast
  have "j cb a h" using K(2) by (rule Comm)
  then show "h \<in> {m. \<exists>x a. j x a m \<and>
    x \<in> {m. \<exists>b c. j b c m \<and> b \<in> B \<and> c \<in> C} \<and> a \<in> A}"
    using K(1) M by blast
qed

lemma seen_step__common_migration:
  fixes left seen :: "int list" and i n :: int
  assumes nonneg: "0 \<le> i" and bound: "i < n"
    and range: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 1 \<le> Znth k left 0 \<and> Znth k left 0 \<le> 1000"
    and len: "Zlength seen = 1001"
    and binary: "\<forall>v. 0 \<le> v \<and> v < 1001 \<longrightarrow> Znth v seen 0 = 0 \<or> Znth v seen 0 = 1"
    and forward: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth (Znth k left 0) seen 0 = 1"
    and backward: "\<forall>v. (0 \<le> v \<and> v < 1001) \<and> Znth v seen 0 = 1 \<longrightarrow> (\<exists>k. (0 \<le> k \<and> k < i) \<and> Znth k left 0 = v)"
  shows "(\<forall>v. (0 \<le> v \<and> v < 1001) \<and> Znth v (replace_Znth (Znth i left 0) 1 seen) 0 = 1 \<longrightarrow> (\<exists>k. (0 \<le> k \<and> k < i + 1) \<and> Znth k left 0 = v)) \<and>
    (\<forall>k. 0 \<le> k \<and> k < i + 1 \<longrightarrow> Znth (Znth k left 0) (replace_Znth (Znth i left 0) 1 seen) 0 = 1) \<and>
    (\<forall>v. 0 \<le> v \<and> v < 1001 \<longrightarrow> Znth v (replace_Znth (Znth i left 0) 1 seen) 0 = 0 \<or> Znth v (replace_Znth (Znth i left 0) 1 seen) 0 = 1)"
proof -
  let ?x = "Znth i left 0"
  let ?new = "replace_Znth ?x (1::int) seen"
  have xr: "1 \<le> ?x \<and> ?x \<le> 1000" using range nonneg bound by blast
  have xb: "0 \<le> ?x" "?x < Zlength seen" using xr len by linarith+
  have lookup: "Znth v ?new 0 = (if v = ?x then 1 else Znth v seen 0)"
    if vb: "0 \<le> v" "v < 1001" for v
  proof (cases "v = ?x")
    case True
    have lookup_value: "Znth ?x ?new 0 = 1" by (rule Znth_replace_Znth_Same[OF xb])
    show ?thesis using True lookup_value by simp
  next
    case False
    have vl: "v < Zlength seen" using vb len by simp
    have neq: "?x \<noteq> v" using False by simp
    have lookup_value: "Znth v ?new 0 = Znth v seen 0"
      by (rule Znth_replace_Znth_Diff[OF xb vb(1) vl neq])
    show ?thesis using lookup_value False by simp
  qed
  have backward_step: "\<exists>k. (0 \<le> k \<and> k < i + 1) \<and> Znth k left 0 = v"
    if vb: "0 \<le> v" "v < 1001" and one: "Znth v ?new 0 = 1" for v
  proof (cases "v = ?x")
    case True
    show ?thesis apply (rule exI[where x=i]) using nonneg True by auto
  next
    case False
    have oldone: "Znth v seen 0 = 1" using lookup[OF vb] one False by simp
    obtain k where kb: "0 \<le> k" "k < i" and kv: "Znth k left 0 = v"
      using backward vb oldone by blast
    have "k < i + 1" using kb by linarith
    then show ?thesis using kb kv by blast
  qed
  have front: "Znth (Znth k left 0) ?new 0 = 1"
    if kb: "0 \<le> k" "k < i + 1" for k
  proof (cases "k = i")
    case True
    have lookup_value: "Znth ?x ?new 0 = 1" by (rule Znth_replace_Znth_Same[OF xb])
    show ?thesis using True lookup_value by simp
  next
    case False
    have ki: "k < i" using kb False by linarith
    have kn: "k < n" using ki bound by linarith
    have kr: "1 \<le> Znth k left 0 \<and> Znth k left 0 \<le> 1000" using range kb kn by blast
    have vk: "0 \<le> Znth k left 0" "Znth k left 0 < 1001" using kr by linarith+
    have oldone: "Znth (Znth k left 0) seen 0 = 1" using forward kb ki by blast
    show ?thesis using lookup[OF vk] oldone by simp
  qed
  have bits: "Znth v ?new 0 = 0 \<or> Znth v ?new 0 = 1"
    if vb: "0 \<le> v" "v < 1001" for v
    using lookup[OF vb] binary vb by auto
  show ?thesis using backward_step front bits by blast
qed

end
