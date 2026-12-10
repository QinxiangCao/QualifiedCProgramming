theory matrix_chain_multiplication_lib
 imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin"
begin

definition MatrixChainDimensionsBounded :: "int list \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainDimensionsBounded dimensions matrix_count \<longleftrightarrow>
 Zlength dimensions  =  matrix_count+1 \<and>
 (\<forall>i. 0 \<le> i \<and> i \<le> matrix_count \<longrightarrow> 1 \<le> Znth i dimensions 0 \<and> Znth i dimensions 0 \<le> 100)"

inductive MatrixChainPlan :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
 for dimensions :: "int list" where
 MatrixChainPlan_single: "0 \<le> (lo::int) \<Longrightarrow> lo+1 < Zlength dimensions \<Longrightarrow> MatrixChainPlan dimensions lo lo 0"
| MatrixChainPlan_join: "0 \<le> (lo::int) \<Longrightarrow> lo \<le> (split_index::int) \<and> split_index < (hi::int) \<Longrightarrow>
 hi+1 < Zlength dimensions \<Longrightarrow> MatrixChainPlan dimensions lo split_index left_cost \<Longrightarrow>
 MatrixChainPlan dimensions (split_index+1) hi right_cost \<Longrightarrow>
 MatrixChainPlan dimensions lo hi (left_cost+right_cost+
 Znth lo dimensions 0 * Znth (split_index+1) dimensions 0 * Znth (hi+1) dimensions 0)"

definition MatrixChainIntervalMinimum :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainIntervalMinimum dimensions lo hi answer \<longleftrightarrow>
 MaxMin.min_value_of_subset (\<le>) (MatrixChainPlan dimensions lo hi) (\<lambda>x. x) answer"
definition MatrixChainMinimumCost :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainMinimumCost dimensions matrix_count answer \<longleftrightarrow>
 Zlength dimensions = matrix_count+1 \<and> MatrixChainIntervalMinimum dimensions 0 (matrix_count-1) answer"
definition MatrixChainTableResult :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainTableResult dimensions table matrix_count \<longleftrightarrow>
 Zlength table = matrix_count*matrix_count \<and> (\<forall>lo hi. 0 \<le> lo \<and> lo \<le> hi \<and> hi < matrix_count \<longrightarrow>
 MatrixChainIntervalMinimum dimensions lo hi (Znth (lo*matrix_count+hi) table 0))"
definition MatrixChainZeroPrefix :: "int list \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainZeroPrefix table done \<longleftrightarrow> Zlength table = done \<and> (\<forall>index. 0 \<le> index \<and> index < done \<longrightarrow> Znth index table 0 = 0)"
definition MatrixChainTableValuesBounded :: "int list \<Rightarrow> bool" where
 "MatrixChainTableValuesBounded table \<longleftrightarrow> (\<forall>index. 0 \<le> index \<and> index < Zlength table \<longrightarrow> 0 \<le> Znth index table 0 \<and> Znth index table 0 \<le> 7000000)"
definition MatrixChainLengthsDone :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainLengthsDone dimensions table matrix_count next_length \<longleftrightarrow>
 1 \<le> next_length \<and> (\<forall>len lo hi. 1 \<le> len \<and> len < next_length \<longrightarrow> hi = lo+len-1 \<longrightarrow>
 0 \<le> lo \<longrightarrow> lo+len \<le> matrix_count \<longrightarrow>
 MatrixChainIntervalMinimum dimensions lo hi (Znth (lo*matrix_count+hi) table 0))"
definition MatrixChainLeftProgress :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainLeftProgress dimensions table matrix_count len next_left \<longleftrightarrow>
 MatrixChainLengthsDone dimensions table matrix_count len \<and> (\<forall>lo hi. 0 \<le> lo \<and> lo < next_left \<longrightarrow>
 hi = lo+len-1 \<longrightarrow> lo+len \<le> matrix_count \<longrightarrow>
 MatrixChainIntervalMinimum dimensions lo hi (Znth (lo*matrix_count+hi) table 0))"
definition MatrixChainSplitCandidate :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainSplitCandidate dimensions table width lo hi split_index candidate \<longleftrightarrow>
 candidate = Znth (lo*width+split_index) table 0 + Znth ((split_index+1)*width+hi) table 0 +
 Znth lo dimensions 0 * Znth (split_index+1) dimensions 0 * Znth (hi+1) dimensions 0"
definition MatrixChainSplitProgress :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainSplitProgress dimensions table matrix_count width len lo next_split best \<longleftrightarrow>
 MatrixChainLeftProgress dimensions table matrix_count len lo \<and>
 (let hi = lo+len-1 in MaxMin.min_value_of_subset (\<le>)
 (\<lambda>candidate. \<exists>split_index. lo \<le> split_index \<and> split_index < next_split \<and>
 MatrixChainSplitCandidate dimensions table width lo hi split_index candidate) (\<lambda>x. x) best)"

context
begin

private lemma minimum_identity:
 "MaxMin.min_value_of_subset (\<le>) P (\<lambda>x::int. x) a \<longleftrightarrow> P a \<and> (\<forall>b. P b \<longrightarrow> a \<le> b)"
 unfolding MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by auto

context
 fixes lo hi split_index matrix_count width len best candidate :: int
 and dimensions table :: "int list"
begin

lemma matrix_chain_zero_table_lengths_done__initialization:
 assumes C: "1 \<le> matrix_count" and D: "Zlength dimensions = matrix_count+1"
 and Z: "MatrixChainZeroPrefix table (matrix_count*matrix_count)"
 shows "MatrixChainLengthsDone dimensions table matrix_count 2"
proof -
 have M: "MatrixChainIntervalMinimum dimensions lo hi (Znth (lo*matrix_count+hi) table 0)"
 if "1 \<le> len \<and> len < 2" "hi = lo+len-1" "0 \<le> lo" "lo+len \<le> matrix_count" for len lo hi
 proof -
 have L: "len = 1" "hi = lo" using that by linarith+
 have I: "0 \<le> lo*matrix_count+lo \<and> lo*matrix_count+lo < matrix_count*matrix_count"
 proof -
 have "lo < matrix_count" using that L by linarith
 have "lo*matrix_count \<le> (matrix_count-1)*matrix_count"
 by (rule mult_right_mono) (use C \<open>lo < matrix_count\<close> in linarith)+
 moreover have "0 \<le> lo*matrix_count" using that C by (intro mult_nonneg_nonneg) linarith+
 ultimately show ?thesis using \<open>lo < matrix_count\<close> that by (simp add: algebra_simps; linarith)
 qed
 have E: "Znth (lo*matrix_count+lo) table 0 = 0" using Z I unfolding MatrixChainZeroPrefix_def by blast
 have P: "MatrixChainPlan dimensions lo lo 0" by (rule MatrixChainPlan_single) (use that D L in linarith)+
 have ONLY: "c = 0" if "MatrixChainPlan dimensions lo lo c" for c
 using that by (cases rule: MatrixChainPlan.cases) auto
 show ?thesis unfolding L E MatrixChainIntervalMinimum_def minimum_identity using P ONLY by auto
 qed
 show ?thesis unfolding MatrixChainLengthsDone_def using M by auto
qed

lemma matrix_chain_plan_linear_upper_bound__candidate_progress:
 assumes D: "MatrixChainDimensionsBounded dimensions matrix_count" and L: "0 \<le> lo"
 and O: "lo \<le> hi" and R: "hi < matrix_count"
 shows "\<exists>cost. MatrixChainPlan dimensions lo hi cost \<and> cost \<le> (hi-lo)*1000000"
proof -
 have AUX: "\<exists>cost. MatrixChainPlan dimensions l r cost \<and> cost \<le> (r-l)*1000000"
 if "0 \<le> l" "l \<le> r" "r < matrix_count" "nat (r-l) = n" for n l r
 using that
 proof (induction n arbitrary: l r)
 case 0
 then have SAME: "r = l" by simp
 have DL: "Zlength dimensions = matrix_count+1" using D unfolding MatrixChainDimensionsBounded_def by blast
 have PLAN: "MatrixChainPlan dimensions l l 0"
   by (rule MatrixChainPlan_single) (use 0 DL SAME in linarith)+
 show ?case using SAME PLAN by (intro exI[where x=0]) auto
 next
 case (Suc n)
 have DIFF: "r-l = int n+1" using Suc.prems by (simp add: nat_eq_iff; linarith)
 have REC1: "0 \<le> l+1" using Suc.prems by linarith
 have REC2: "l+1 \<le> r" using DIFF by linarith
 have REC3: "r < matrix_count" using Suc.prems by blast
 have EQ: "r-(l+1) = int n" using DIFF by linarith
 have REC4: "nat (r-(l+1)) = n" using EQ by simp
 note REC = REC1 REC2 REC3 REC4
 obtain c where P: "MatrixChainPlan dimensions (l+1) r c" and B: "c \<le> (r-(l+1))*1000000" using Suc.IH[OF REC] by blast
 have DD: "Zlength dimensions = matrix_count+1" and DB: "\<forall>i. 0 \<le> i \<and> i \<le> matrix_count \<longrightarrow> 1 \<le> Znth i dimensions 0 \<and> Znth i dimensions 0 \<le> 100"
 using D unfolding MatrixChainDimensionsBounded_def by auto
 have IL: "0 \<le> l \<and> l \<le> matrix_count" and IM: "0 \<le> l+1 \<and> l+1 \<le> matrix_count" and IR: "0 \<le> r+1 \<and> r+1 \<le> matrix_count"
 using Suc.prems DIFF by linarith+
 have A: "1 \<le> Znth l dimensions 0" "Znth l dimensions 0 \<le> 100"
 and BB: "1 \<le> Znth (l+1) dimensions 0" "Znth (l+1) dimensions 0 \<le> 100"
 and CC: "1 \<le> Znth (r+1) dimensions 0" "Znth (r+1) dimensions 0 \<le> 100"
 using DB IL IM IR by blast+
 have AB: "Znth l dimensions 0 * Znth (l+1) dimensions 0 \<le> 10000"
 using mult_mono[OF A(2) BB(2)] A BB by auto
 have ABC: "Znth l dimensions 0 * Znth (l+1) dimensions 0 * Znth (r+1) dimensions 0 \<le> 1000000"
 using mult_mono[OF AB CC(2)] A BB CC by auto
 have SINGLE: "MatrixChainPlan dimensions l l 0" by (rule MatrixChainPlan_single) (use Suc.prems DD DIFF in linarith)+
 have JOIN: "MatrixChainPlan dimensions l r (0+c+Znth l dimensions 0*Znth (l+1) dimensions 0*Znth (r+1) dimensions 0)"
 by (rule MatrixChainPlan_join[OF Suc.prems(1) _ _ SINGLE P]) (use Suc.prems DD DIFF in linarith)+
 show ?case using JOIN B ABC by (intro exI[where x = "c+Znth l dimensions 0*Znth (l+1) dimensions 0*Znth (r+1) dimensions 0"]) (auto; linarith)
 qed
 show ?thesis by (rule AUX[OF L O R refl])
qed

lemma matrix_chain_interval_minimum_upper_bound__candidate_progress:
 assumes "MatrixChainDimensionsBounded dimensions matrix_count" "0 \<le> lo" "lo \<le> hi" "hi < matrix_count"
 "MatrixChainIntervalMinimum dimensions lo hi answer"
 shows "answer \<le> (hi-lo)*1000000"
 using matrix_chain_plan_linear_upper_bound__candidate_progress[OF assms(1-4)] assms(5)
 unfolding MatrixChainIntervalMinimum_def minimum_identity by fastforce

lemma matrix_chain_split_progress_initial__candidate_progress:
 assumes "MatrixChainLeftProgress dimensions table matrix_count len lo"
 shows "MatrixChainSplitProgress dimensions table matrix_count width len lo (lo+1)
 (Znth (lo*width+lo) table 0 + Znth ((lo+1)*width+(lo+len-1)) table 0 +
 Znth lo dimensions 0*Znth (lo+1) dimensions 0*Znth ((lo+len-1)+1) dimensions 0)"
 using assms unfolding MatrixChainSplitProgress_def Let_def minimum_identity MatrixChainSplitCandidate_def
 by (auto; presburger)

private lemma candidates_extend:
 fixes f :: "int \<Rightarrow> int"
 assumes LOWER: "lo \<le> split_index"
 shows "(\<exists>r. lo \<le> r \<and> r < split_index+1 \<and> x = f r) \<longleftrightarrow>
   ((\<exists>r. lo \<le> r \<and> r < split_index \<and> x = f r) \<or> x = f split_index)"
proof
 assume "\<exists>r. lo \<le> r \<and> r < split_index+1 \<and> x = f r"
 then obtain r where B: "lo \<le> r" "r < split_index+1" "x = f r" by blast
 show "(\<exists>r. lo \<le> r \<and> r < split_index \<and> x = f r) \<or> x = f split_index"
 proof (cases "r < split_index")
   case True then show ?thesis using B by blast
 next
   case False
   then have "r = split_index" using B by linarith
   then show ?thesis using B by simp
 qed
next
 assume "(\<exists>r. lo \<le> r \<and> r < split_index \<and> x = f r) \<or> x = f split_index"
 then show "\<exists>r. lo \<le> r \<and> r < split_index+1 \<and> x = f r"
 proof
   assume "\<exists>r. lo \<le> r \<and> r < split_index \<and> x = f r"
   then obtain r where B: "lo \<le> r" "r < split_index" "x = f r" by blast
   have "r < split_index+1" using B by linarith
   then show ?thesis using B by blast
 next
   assume "x = f split_index"
   then show ?thesis using LOWER by (intro exI[where x=split_index]) auto
 qed
qed

lemma matrix_chain_split_progress_better__min_update:
 assumes "lo \<le> split_index" "candidate < best"
 "MatrixChainSplitCandidate dimensions table width lo (lo+len-1) split_index candidate"
 "MatrixChainSplitProgress dimensions table matrix_count width len lo split_index best"
 shows "MatrixChainSplitProgress dimensions table matrix_count width len lo (split_index+1) candidate"
proof -
 let ?P = "\<lambda>x. \<exists>r. lo \<le> r \<and> r < split_index \<and> MatrixChainSplitCandidate dimensions table width lo (lo+len-1) r x"
 let ?Q = "\<lambda>x. \<exists>r. lo \<le> r \<and> r < split_index+1 \<and> MatrixChainSplitCandidate dimensions table width lo (lo+len-1) r x"
 have EXT: "?Q x \<longleftrightarrow> ?P x \<or> x = candidate" for x
   using candidates_extend[OF assms(1), where f="\<lambda>r. Znth (lo*width+r) table 0 + Znth ((r+1)*width+(lo+len-1)) table 0 + Znth lo dimensions 0 * Znth (r+1) dimensions 0 * Znth ((lo+len-1)+1) dimensions 0" and x=x] assms(3)
   unfolding MatrixChainSplitCandidate_def by simp
 have LP: "MatrixChainLeftProgress dimensions table matrix_count len lo"
   and OLD: "?P best" and LEAST: "\<forall>x. ?P x \<longrightarrow> best \<le> x"
   using assms(4) unfolding MatrixChainSplitProgress_def Let_def minimum_identity by auto
 have MEM: "?Q candidate" using EXT[of candidate] by simp
 have LE: "candidate \<le> x" if Q: "?Q x" for x
 proof -
   have "?P x \<or> x = candidate" using Q EXT[of x] by blast
   then show ?thesis
   proof
     assume "?P x"
     then have "best \<le> x" using LEAST by blast
     then show ?thesis using assms(2) by linarith
   next
     assume "x = candidate" then show ?thesis by simp
   qed
 qed
 show ?thesis using LP MEM LE unfolding MatrixChainSplitProgress_def Let_def minimum_identity by blast
qed

lemma matrix_chain_split_progress_not_better__min_update:
 assumes "lo \<le> split_index" "best \<le> candidate"
 "MatrixChainSplitCandidate dimensions table width lo (lo+len-1) split_index candidate"
 "MatrixChainSplitProgress dimensions table matrix_count width len lo split_index best"
 shows "MatrixChainSplitProgress dimensions table matrix_count width len lo (split_index+1) best"
proof -
 let ?P = "\<lambda>x. \<exists>r. lo \<le> r \<and> r < split_index \<and> MatrixChainSplitCandidate dimensions table width lo (lo+len-1) r x"
 let ?Q = "\<lambda>x. \<exists>r. lo \<le> r \<and> r < split_index+1 \<and> MatrixChainSplitCandidate dimensions table width lo (lo+len-1) r x"
 have EXT: "?Q x \<longleftrightarrow> ?P x \<or> x = candidate" for x
   using candidates_extend[OF assms(1), where f="\<lambda>r. Znth (lo*width+r) table 0 + Znth ((r+1)*width+(lo+len-1)) table 0 + Znth lo dimensions 0 * Znth (r+1) dimensions 0 * Znth ((lo+len-1)+1) dimensions 0" and x=x] assms(3)
   unfolding MatrixChainSplitCandidate_def by simp
 have LP: "MatrixChainLeftProgress dimensions table matrix_count len lo"
   and OLD: "?P best" and LEAST: "\<forall>x. ?P x \<longrightarrow> best \<le> x"
   using assms(4) unfolding MatrixChainSplitProgress_def Let_def minimum_identity by auto
 have MEM: "?Q best" using EXT[of best] OLD by simp
 have LE: "best \<le> x" if Q: "?Q x" for x
 proof -
   have "?P x \<or> x = candidate" using Q EXT[of x] by blast
   then show ?thesis
   proof
     assume "?P x" then show ?thesis using LEAST by blast
   next
     assume "x = candidate" then show ?thesis using assms(2) by simp
   qed
 qed
 show ?thesis using LP MEM LE unfolding MatrixChainSplitProgress_def Let_def minimum_identity by blast
qed

lemma matrix_chain_split_progress_complete__min_update:
 assumes LEN: "2 \<le> len" and L: "0 \<le> lo" and RR: "hi = lo+len-1" and R: "hi < matrix_count"
 and DIM: "hi+1 < Zlength dimensions"
 and SP: "MatrixChainSplitProgress dimensions table matrix_count matrix_count len lo hi best"
 shows "MatrixChainIntervalMinimum dimensions lo hi best"
proof -
 have DONE: "MatrixChainLengthsDone dimensions table matrix_count len"
 and ROOT: "\<exists>k. lo \<le> k \<and> k < hi \<and> MatrixChainSplitCandidate dimensions table matrix_count lo hi k best"
 and LEAST: "\<And>k c. lo \<le> k \<Longrightarrow> k < hi \<Longrightarrow> MatrixChainSplitCandidate dimensions table matrix_count lo hi k c \<Longrightarrow> best \<le> c"
 using SP RR unfolding MatrixChainSplitProgress_def MatrixChainLeftProgress_def Let_def minimum_identity by auto
 have SUB: "MatrixChainIntervalMinimum dimensions a b (Znth (a*matrix_count+b) table 0)"
 if "lo \<le> a" "a \<le> b" "b \<le> hi" "b-a+1 < len" for a b
 proof -
 have RULE: "\<And>n a b. 1 \<le> n \<and> n < len \<Longrightarrow> b = a+n-1 \<Longrightarrow> 0 \<le> a \<Longrightarrow> a+n \<le> matrix_count \<Longrightarrow>
 MatrixChainIntervalMinimum dimensions a b (Znth (a*matrix_count+b) table 0)"
 using DONE unfolding MatrixChainLengthsDone_def by blast
 show ?thesis by (rule RULE[where n="b-a+1" and a=a and b=b]) (use that LEN L R RR in linarith)+
 qed
 obtain k where K: "lo \<le> k" "k < hi" "MatrixChainSplitCandidate dimensions table matrix_count lo hi k best" using ROOT by blast
 have LEFT_MIN: "MatrixChainIntervalMinimum dimensions lo k (Znth (lo*matrix_count+k) table 0)"
   by (rule SUB) (use K RR in linarith)+
 have MR: "MatrixChainIntervalMinimum dimensions (k+1) hi (Znth ((k+1)*matrix_count+hi) table 0)"
   by (rule SUB) (use K RR in linarith)+
 have LEFT: "MatrixChainPlan dimensions lo k (Znth (lo*matrix_count+k) table 0)"
   using LEFT_MIN unfolding MatrixChainIntervalMinimum_def minimum_identity by blast
 have RIGHT: "MatrixChainPlan dimensions (k+1) hi (Znth ((k+1)*matrix_count+hi) table 0)"
   using MR unfolding MatrixChainIntervalMinimum_def minimum_identity by blast
 have PLAN: "MatrixChainPlan dimensions lo hi best"
 using MatrixChainPlan_join[OF L _ DIM LEFT RIGHT] K unfolding MatrixChainSplitCandidate_def by auto
 have BOUND: "best \<le> c" if P: "MatrixChainPlan dimensions lo hi c" for c
 using P
 proof (cases rule: MatrixChainPlan.cases)
 case MatrixChainPlan_single
 then show ?thesis using LEN RR by linarith
 next
 case (MatrixChainPlan_join k lc rc)
 have MLEFT: "MatrixChainIntervalMinimum dimensions lo k (Znth (lo*matrix_count+k) table 0)"
   by (rule SUB) (use MatrixChainPlan_join RR in linarith)+
 have MRIGHT: "MatrixChainIntervalMinimum dimensions (k+1) hi (Znth ((k+1)*matrix_count+hi) table 0)"
   by (rule SUB) (use MatrixChainPlan_join RR in linarith)+
 have MINL: "Znth (lo*matrix_count+k) table 0 \<le> lc"
   using MLEFT MatrixChainPlan_join unfolding MatrixChainIntervalMinimum_def minimum_identity by blast
 have MINR: "Znth ((k+1)*matrix_count+hi) table 0 \<le> rc"
   using MRIGHT MatrixChainPlan_join unfolding MatrixChainIntervalMinimum_def minimum_identity by blast
 have "best \<le> Znth (lo*matrix_count+k) table 0 + Znth ((k+1)*matrix_count+hi) table 0 +
 Znth lo dimensions 0*Znth (k+1) dimensions 0*Znth (hi+1) dimensions 0"
 by (rule LEAST[where k=k]) (use MatrixChainPlan_join in \<open>auto simp: MatrixChainSplitCandidate_def\<close>)
 then show ?thesis using MINL MINR MatrixChainPlan_join by linarith
 qed
 show ?thesis unfolding MatrixChainIntervalMinimum_def minimum_identity using PLAN BOUND by blast
qed

end

end

definition MatrixChainOptimalCost :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainOptimalCost dimensions chain_count answer \<longleftrightarrow> MatrixChainIntervalMinimum dimensions 0 (chain_count-1) answer"
definition MatrixChainTableComplete :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainTableComplete dimensions table chain_count \<longleftrightarrow> (\<forall>lo hi. 0 \<le> lo \<and> lo \<le> hi \<and> hi < chain_count \<longrightarrow>
 MatrixChainIntervalMinimum dimensions lo hi (Znth (lo*chain_count+hi) table 0))"
definition MatrixChainLengthsComplete :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainLengthsComplete dimensions table chain_count next_index \<longleftrightarrow> (\<forall>len lo hi. 1 \<le> len \<and> len < next_index \<longrightarrow>
 hi = lo+len-1 \<longrightarrow> 0 \<le> lo \<longrightarrow> lo+len \<le> chain_count \<longrightarrow>
 MatrixChainIntervalMinimum dimensions lo hi (Znth (lo*chain_count+hi) table 0))"
definition MatrixChainLeftComplete :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainLeftComplete dimensions table chain_count len next_index \<longleftrightarrow>
 MatrixChainLengthsComplete dimensions table chain_count len \<and> (\<forall>lo hi. 0 \<le> lo \<and> lo < next_index \<longrightarrow>
 hi = lo+len-1 \<longrightarrow> lo+len \<le> chain_count \<longrightarrow>
 MatrixChainIntervalMinimum dimensions lo hi (Znth (lo*chain_count+hi) table 0))"
definition MatrixChainSplitMinimum :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
 "MatrixChainSplitMinimum dimensions table chain_count width len lo next_index best \<longleftrightarrow>
 MatrixChainLeftComplete dimensions table chain_count len lo \<and> MaxMin.min_value_of_subset (\<le>)
 (\<lambda>candidate. \<exists>split_index. lo \<le> split_index \<and> split_index < next_index \<and>
 MatrixChainSplitCandidate dimensions table width lo (lo+len-1) split_index candidate) (\<lambda>x. x) best"

end
