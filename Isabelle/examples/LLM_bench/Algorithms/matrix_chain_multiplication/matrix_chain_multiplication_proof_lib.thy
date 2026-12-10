theory matrix_chain_multiplication_proof_lib imports matrix_chain_multiplication_goal begin

lemma dimensions_bounded__candidate_update:
  fixes ds :: "int list" and n :: int
  assumes L: "Zlength ds = n+1"
    and A: "list_all ((<=) (1::int)) ds"
    and B: "list_all ((>=) (100::int)) ds"
  shows "MatrixChainDimensionsBounded ds n"
proof -
  have V: "1 \<le> Znth i ds 0 \<and> Znth i ds 0 \<le> 100"
    if "0 \<le> i \<and> i \<le> n" for i
  proof -
    have N: "nat i < length ds" using that L unfolding Zlength_def by linarith
    have M: "ds ! nat i \<in> set ds" by (rule nth_mem[OF N])
    show ?thesis using A B M N unfolding Znth_def list_all_iff by simp
  qed
  show ?thesis unfolding MatrixChainDimensionsBounded_def using L V by blast
qed

lemma candidate_upper_bound__candidate_update:
  fixes n len lo hi k :: int and ds tab :: "int list"
  assumes N: "1 \<le> n" "n \<le> 8" and L: "2 \<le> len" "len \<le> n"
    and O: "0 \<le> lo" "lo+len \<le> n" and H: "hi = lo+len-1"
    and K: "lo \<le> k" "k < hi"
    and D: "MatrixChainDimensionsBounded ds n"
    and C: "MatrixChainLengthsComplete ds tab n len"
  shows "Znth (lo*n+k) tab 0 + Znth ((k+1)*n+hi) tab 0 +
    Znth lo ds 0 * Znth (k+1) ds 0 * Znth (hi+1) ds 0 \<le> 7000000"
proof -
  have CL: "MatrixChainIntervalMinimum ds lo k (Znth (lo*n+k) tab 0)"
    using C K O H unfolding MatrixChainLengthsComplete_def
    by (elim allE[where x="k-lo+1"] allE[where x=lo] allE[where x=k]) (simp; linarith)
  have CR: "MatrixChainIntervalMinimum ds (k+1) hi (Znth ((k+1)*n+hi) tab 0)"
    using C K O H unfolding MatrixChainLengthsComplete_def
    by (elim allE[where x="hi-k"] allE[where x="k+1"] allE[where x=hi]) (simp; linarith)
  have KL: "k < n" and K0: "0 \<le> k+1" and KO: "k+1 \<le> hi" and HR: "hi < n"
    using K O H by linarith+
  have BL: "Znth (lo*n+k) tab 0 \<le> (k-lo)*1000000"
    by (rule matrix_chain_interval_minimum_upper_bound__candidate_progress[OF D O(1) K(1) KL CL])
  have BR: "Znth ((k+1)*n+hi) tab 0 \<le> (hi-(k+1))*1000000"
    by (rule matrix_chain_interval_minimum_upper_bound__candidate_progress[OF D K0 KO HR CR])
  have DB: "\<forall>i. 0 \<le> i \<and> i \<le> n \<longrightarrow> 1 \<le> Znth i ds 0 \<and> Znth i ds 0 \<le> 100"
    using D unfolding MatrixChainDimensionsBounded_def by blast
  have IL: "0 \<le> lo \<and> lo \<le> n" and IM: "0 \<le> k+1 \<and> k+1 \<le> n"
    and IR: "0 \<le> hi+1 \<and> hi+1 \<le> n" using O K H by linarith+
  have A: "1 \<le> Znth lo ds 0" "Znth lo ds 0 \<le> 100"
    and B: "1 \<le> Znth (k+1) ds 0" "Znth (k+1) ds 0 \<le> 100"
    and E: "1 \<le> Znth (hi+1) ds 0" "Znth (hi+1) ds 0 \<le> 100"
    using DB IL IM IR by blast+
  have AB: "Znth lo ds 0 * Znth (k+1) ds 0 \<le> 10000"
    using mult_mono[OF A(2) B(2)] A B by auto
  have ABC: "Znth lo ds 0 * Znth (k+1) ds 0 * Znth (hi+1) ds 0 \<le> 1000000"
    using mult_mono[OF AB E(2)] A B E by auto
  have LEN: "len-1 \<le> 7" using L N by linarith
  have M: "(len-1)*1000000 \<le> 7*1000000"
    by (rule mult_right_mono[OF LEN]) simp
  have E: "(k-lo)*1000000 + (hi-(k+1))*1000000 + 1000000 = (len-1)*1000000"
    by (simp add: H algebra_simps)
  show ?thesis
  proof (rule order_trans)
    show "Znth (lo*n+k) tab 0 + Znth ((k+1)*n+hi) tab 0 +
      Znth lo ds 0 * Znth (k+1) ds 0 * Znth (hi+1) ds 0 \<le>
      (k-lo)*1000000 + (hi-(k+1))*1000000 + 1000000"
      by (rule add_mono[OF add_mono[OF BL BR] ABC])
    show "(k-lo)*1000000 + (hi-(k+1))*1000000 + 1000000 \<le> 7000000"
      using M unfolding E by simp
  qed
qed

lemma row_index_bound__candidate_update:
  fixes n a b :: int
  assumes "0 < n" "0 \<le> a" "a < n" "0 \<le> b" "b < n"
  shows "0 \<le> a*n+b" "a*n+b < n*n"
proof -
  have "0 \<le> a*n" using assms by (intro mult_nonneg_nonneg) auto
  then show "0 \<le> a*n+b" using assms by linarith
  have "(a+1)*n \<le> n*n" using assms by (intro mult_right_mono) auto
  then show "a*n+b < n*n" using assms by (simp add: algebra_simps; linarith)
qed

lemma row_index_injective__candidate_update:
  fixes n a b c d :: int
  assumes "0 < n" "0 \<le> b" "b < n" "0 \<le> d" "d < n"
    "a*n+b = c*n+d"
  shows "a=c \<and> b=d"
proof -
  have AC: "\<not> a<c"
  proof
    assume "a<c"
    then have "(a+1)*n \<le> c*n" using assms(1) by (intro mult_right_mono) auto
    then show False using assms by (simp add: algebra_simps; linarith)
  qed
  have CA: "\<not> c<a"
  proof
    assume "c<a"
    then have "(c+1)*n \<le> a*n" using assms(1) by (intro mult_right_mono) auto
    then show False using assms by (simp add: algebra_simps; linarith)
  qed
  show ?thesis using AC CA assms by auto
qed

lemma complete_cell_update__candidate_update:
  fixes n len lo hi best :: int
  assumes N: "1 \<le> n" and L: "2 \<le> len" "len \<le> n"
    and LO: "0 \<le> lo" "lo+len \<le> n" and HI: "hi=lo+len-1"
    and SIZE: "Zlength table=n*n"
    and OLD: "MatrixChainLeftComplete dimensions table n len lo"
    and MIN: "MatrixChainIntervalMinimum dimensions lo hi best"
  shows "MatrixChainLeftComplete dimensions (replace_Znth (lo*n+hi) best table) n len (lo+1)"
proof -
  let ?new = "replace_Znth (lo*n+hi) best table"
  have HB: "0 \<le> hi" "hi<n" "lo<n" using N L LO HI by linarith+
  have IB: "0 \<le> lo*n+hi" "lo*n+hi<Zlength table"
    using row_index_bound__candidate_update[of n lo hi] N LO HB SIZE by auto
  have SAME: "Znth (lo*n+hi) ?new 0=best" by (rule Znth_replace_Znth_Same[OF IB])
  have DIFFERENT: "Znth (a*n+b) ?new 0=Znth (a*n+b) table 0"
    if AB: "0 \<le> a" "a<n" "0 \<le> b" "b<n" "a\<noteq>lo \<or> b\<noteq>hi" for a b
  proof -
    have JB: "0 \<le> a*n+b" "a*n+b<Zlength table"
      using row_index_bound__candidate_update[of n a b] AB N SIZE by auto
    have NE: "lo*n+hi \<noteq> a*n+b"
      using row_index_injective__candidate_update[where n=n and a=lo and b=hi and c=a and d=b] N HB AB by auto
    show ?thesis by (rule Znth_replace_Znth_Diff[OF IB JB NE])
  qed
  have SHORT: "MatrixChainLengthsComplete dimensions ?new n len"
  unfolding MatrixChainLengthsComplete_def
  proof (intro allI impI)
    fix k a b
    assume K: "1 \<le> k \<and> k<len" and B: "b=a+k-1" and A: "0 \<le> a" and END: "a+k\<le>n"
    have BOUNDS: "a<n" "0\<le>b" "b<n" using K B A END by linarith+
    have NE: "a\<noteq>lo \<or> b\<noteq>hi" using K B HI by auto
    have EQ: "Znth (a*n+b) ?new 0=Znth (a*n+b) table 0"
      by (rule DIFFERENT[OF A BOUNDS(1,2,3) NE])
    have "MatrixChainLengthsComplete dimensions table n len"
      using OLD unfolding MatrixChainLeftComplete_def by blast
    then have "MatrixChainIntervalMinimum dimensions a b (Znth (a*n+b) table 0)"
      using K B A END unfolding MatrixChainLengthsComplete_def by blast
    then show "MatrixChainIntervalMinimum dimensions a b (Znth (a*n+b) ?new 0)" by (simp only: EQ)
  qed
  have EARLIER: "MatrixChainIntervalMinimum dimensions a b (Znth (a*n+b) ?new 0)"
    if AB: "0\<le>a \<and> a<lo+1" "b=a+len-1" "a+len\<le>n" for a b
  proof (cases "a=lo")
    case True
    then show ?thesis using MIN SAME AB HI by simp
  next
    case False
    have BOUNDS: "0\<le>a" "a<n" "0\<le>b" "b<n" using AB L by linarith+
    have EQ: "Znth (a*n+b) ?new 0=Znth (a*n+b) table 0"
      using DIFFERENT[OF BOUNDS] False by blast
    have "a<lo" using AB False by linarith
    then have "MatrixChainIntervalMinimum dimensions a b (Znth (a*n+b) table 0)"
      using OLD AB unfolding MatrixChainLeftComplete_def by blast
    then show ?thesis by (simp only: EQ)
  qed
  show ?thesis using SHORT EARLIER unfolding MatrixChainLeftComplete_def by blast
qed

lemma minimum_progress_bridge__candidate_update:
  assumes "1 \<le> len"
  shows "MatrixChainSplitMinimum d t n w len lo k b \<longleftrightarrow>
    MatrixChainSplitProgress d t n w len lo k b"
  using assms unfolding MatrixChainSplitMinimum_def MatrixChainSplitProgress_def
    MatrixChainLeftComplete_def MatrixChainLeftProgress_def
    MatrixChainLengthsComplete_def MatrixChainLengthsDone_def Let_def by simp

lemma row_index__base_bounds_release:
  fixes n r c :: int
  assumes "1 \<le> n" "0 \<le> r" "r < n" "0 \<le> c" "c < n"
  shows "0 \<le> r*n+c \<and> r*n+c < n*n"
proof -
  have P: "0 \<le> r*n" using assms by (intro mult_nonneg_nonneg) linarith+
  have U: "r*n \<le> (n-1)*n"
    by (rule mult_right_mono) (use assms in linarith)+
  show ?thesis using P U assms by (simp add: algebra_simps; linarith)
qed

lemma nth_property__base_bounds_release:
  assumes A: "list_all P xs" and I: "0 \<le> i" "i < Zlength xs"
  shows "P (Znth i xs d)"
proof -
  have B: "nat i < length xs" using I by simp
  have "P (xs ! nat i)" using A nth_mem[OF B] by (simp add: list_all_iff)
  then show ?thesis using B by (simp add: Positional.Znth_def)
qed

lemma lengths_advance__base_bounds_release:
  assumes H: "MatrixChainLeftComplete ds table n len next_index"
    and exit: "n < next_index + len"
  shows "MatrixChainLengthsComplete ds table n (len+1)"
proof (unfold MatrixChainLengthsComplete_def, intro allI impI)
  fix k lo hi
  assume k: "1 \<le> k \<and> k < len+1" and hi: "hi = lo+k-1"
    and lo: "0 \<le> lo" and bound: "lo+k \<le> n"
  show "MatrixChainIntervalMinimum ds lo hi (Znth (lo*n+hi) table 0)"
  proof (cases "k < len")
    case True
    have old: "MatrixChainLengthsComplete ds table n len"
      using H unfolding MatrixChainLeftComplete_def by blast
    show ?thesis using old k True hi lo bound
      unfolding MatrixChainLengthsComplete_def by blast
  next
    case False
    have eq: "k=len" using k False by linarith
    have lt: "lo<next_index" using bound exit eq by linarith
    show ?thesis using H lo lt hi bound eq
      unfolding MatrixChainLeftComplete_def by blast
  qed
qed

lemma lengths_result__base_bounds_release:
  assumes H: "MatrixChainLengthsComplete ds table n len"
    and pos: "1 \<le> n" and exit: "n < len"
  shows "MatrixChainOptimalCost ds n (Znth (n-1) table 0)"
proof -
  note universal = H[unfolded MatrixChainLengthsComplete_def]
  note selected = universal[THEN spec, of n, THEN spec, of 0, THEN spec, of "n-1"]
  have "MatrixChainIntervalMinimum ds 0 (n-1) (Znth (0*n+(n-1)) table 0)"
    using selected pos exit by simp
  then show ?thesis unfolding MatrixChainOptimalCost_def by simp
qed
end
