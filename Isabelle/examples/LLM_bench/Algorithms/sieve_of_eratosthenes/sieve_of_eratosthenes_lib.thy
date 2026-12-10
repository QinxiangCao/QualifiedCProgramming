theory sieve_of_eratosthenes_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "AUXLib.MonotonicList"
begin

definition StrictPrime :: "int \<Rightarrow> bool" where
  "StrictPrime p \<longleftrightarrow> 1 < p \<and> (\<forall>d. 0 < d \<longrightarrow> d dvd p \<longrightarrow> d = 1 \<or> d = p)"

definition HasProperDivisorBelow :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "HasProperDivisorBelow bound k \<longleftrightarrow> (\<exists>d. 2 \<le> d \<and> d < bound \<and> d < k \<and> d dvd k)"

definition ExactZeroOne :: "bool \<Rightarrow> int \<Rightarrow> bool" where
  "ExactZeroOne P v \<longleftrightarrow> (P \<and> v = 0) \<or> (\<not> P \<and> v = 1)"

definition PrimeIndicatorList :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "PrimeIndicatorList n vs \<longleftrightarrow> Zlength vs = n \<and>
    (\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow>
      (StrictPrime k \<and> Znth (k - 1) vs 0 = 1) \<or>
      (\<not> StrictPrime k \<and> Znth (k - 1) vs 0 = 0))"

definition SieveInitPrefix :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "SieveInitPrefix n next vs \<longleftrightarrow> Zlength vs = n \<and>
    list_all (\<lambda>v. v = 1) (sublist 0 (next - 1) vs)"

definition SieveStage :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "SieveStage n bound vs \<longleftrightarrow> Zlength vs = n \<and>
    (\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow>
      (k = 1 \<and> Znth (k - 1) vs 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow bound k) (Znth (k - 1) vs 0)))"

definition ProcessedMultiple :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ProcessedMultiple factor next k \<longleftrightarrow> 2 * factor \<le> k \<and> k < next \<and> factor dvd k"

definition SieveMarkState :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "SieveMarkState n factor next vs \<longleftrightarrow> factor dvd next \<and> Zlength vs = n \<and>
    (\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow>
      (k = 1 \<and> Znth (k - 1) vs 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow factor k \<or>
        ProcessedMultiple factor next k) (Znth (k - 1) vs 0)))"

lemma StrictPrime_iff_no_proper_divisor:
  assumes p: "1 < p"
  shows "StrictPrime p \<longleftrightarrow> \<not> HasProperDivisorBelow p p"
proof
  assume prime: "StrictPrime p"
  show "\<not> HasProperDivisorBelow p p"
    using prime unfolding StrictPrime_def HasProperDivisorBelow_def by force
next
  assume none: "\<not> HasProperDivisorBelow p p"
  have divisors: "\<And>d. 0 < d \<Longrightarrow> d dvd p \<Longrightarrow> d = 1 \<or> d = p"
  proof -
    fix d :: int
    assume dp: "0 < d" and dvd: "d dvd p"
    have "d \<le> p" using dvd_imp_le_int[of p d] p dp dvd by simp
    moreover have "d \<noteq> 1 \<Longrightarrow> d \<noteq> p \<Longrightarrow> False"
    proof -
      assume "d \<noteq> 1" "d \<noteq> p"
      then have "2 \<le> d" "d < p" using dp calculation by linarith+
      then have "HasProperDivisorBelow p p" unfolding HasProperDivisorBelow_def using dvd by blast
      then show False using none by contradiction
    qed
    ultimately show "d = 1 \<or> d = p" by blast
  qed
  show "StrictPrime p" unfolding StrictPrime_def using p divisors by blast
qed

lemma StrictPrime_iff_no_divisor_below:
  assumes "1 < k" "k < bound"
  shows "StrictPrime k \<longleftrightarrow> \<not> HasProperDivisorBelow bound k"
  using StrictPrime_iff_no_proper_divisor[OF assms(1)] assms
  unfolding HasProperDivisorBelow_def by (auto; linarith)

lemma SieveStage_implies_PrimeIndicatorList:
  assumes "n < bound" "SieveStage n bound vs"
  shows "PrimeIndicatorList n vs"
proof -
  have len: "Zlength vs = n" and stage: "\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow>
      (k = 1 \<and> Znth (k - 1) vs 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow bound k) (Znth (k - 1) vs 0))"
    using assms(2) unfolding SieveStage_def by blast+
  show ?thesis unfolding PrimeIndicatorList_def
  proof (intro conjI allI impI)
    show "Zlength vs = n" by fact
    fix k :: int
    assume range: "1 \<le> k \<and> k \<le> n"
    note s = mp[OF spec[OF stage, of k] range]
    have eq: "2 \<le> k \<Longrightarrow> StrictPrime k \<longleftrightarrow> \<not> HasProperDivisorBelow bound k"
      using assms(1) range by (intro StrictPrime_iff_no_divisor_below; linarith)
    show "(StrictPrime k \<and> Znth (k - 1) vs 0 = 1) \<or>
      (\<not> StrictPrime k \<and> Znth (k - 1) vs 0 = 0)"
      using s eq unfolding ExactZeroOne_def StrictPrime_def by auto
  qed
qed

lemma SieveInitPrefix_start__sieve_invariants:
  assumes "Zlength vs = n"
  shows "SieveInitPrefix n 1 vs"
  using assms unfolding SieveInitPrefix_def by (simp add: sublist_def)

lemma SieveInitPrefix_step__sieve_invariants:
  assumes nb: "1 \<le> next" "next \<le> n" and prefix: "SieveInitPrefix n next vs"
  shows "SieveInitPrefix n (next + 1) (replace_Znth (next - 1) 1 vs)"
proof -
  have len: "Zlength vs = n" and old: "list_all (\<lambda>v. v = 1) (sublist 0 (next - 1) vs)"
    using prefix unfolding SieveInitPrefix_def by blast+
  have lookup: "\<And>k. 0 \<le> k \<Longrightarrow> k < next \<Longrightarrow>
    Znth k (replace_Znth (next - 1) 1 vs) 0 = 1"
  proof -
    fix k :: int
    assume kb: "0 \<le> k" "k < next"
    show "Znth k (replace_Znth (next - 1) 1 vs) 0 = 1"
    proof (cases "k = next - 1")
      case True
      show ?thesis unfolding True by (rule Znth_replace_Znth_Same; use len nb in linarith)
    next
      case False
      have kold: "k < next - 1" using kb False by linarith
      have size: "Zlength (sublist 0 (next - 1) vs) = next - 1"
        using len nb by (intro Zlength_sublist0; linarith)
      have oi: "\<forall>i. 0 \<le> i \<and> i < Zlength (sublist 0 (next - 1) vs) \<longrightarrow>
          Znth i (sublist 0 (next - 1) vs) 0 = 1"
        by (rule iffD1[OF Forall_Znth old])
      have ib: "0 \<le> k \<and> k < Zlength (sublist 0 (next - 1) vs)" using kb kold size by linarith
      have one: "Znth k (sublist 0 (next - 1) vs) 0 = 1"
        by (rule mp[OF spec[OF oi, of k] ib])
      have read: "Znth k vs 0 = 1" using one Znth_sublist0[OF kb(1) kold, of vs 0] by simp
      have diff: "Znth k (replace_Znth (next - 1) 1 vs) 0 = Znth k vs 0"
        by (rule Znth_replace_Znth_Diff; use nb len kb False in linarith)
      show ?thesis using diff read by simp
    qed
  qed
  have size: "Zlength (sublist 0 next (replace_Znth (next - 1) 1 vs)) = next"
  proof (rule Zlength_sublist0)
    show "0 \<le> next" using nb by linarith
    show "next \<le> Zlength (replace_Znth (next - 1) 1 vs)"
      using nb(2) len by (simp only: Zlength_replace_Znth)
  qed
  have all: "list_all (\<lambda>v. v = 1) (sublist 0 next (replace_Znth (next - 1) 1 vs))"
  proof (rule iffD2[OF Forall_Znth[where d=0]], intro allI impI)
    fix k :: int
    assume kb: "0 \<le> k \<and> k < Zlength (sublist 0 next (replace_Znth (next - 1) 1 vs))"
    have b: "0 \<le> k" "k < next" using kb size by linarith+
    show "Znth k (sublist 0 next (replace_Znth (next - 1) 1 vs)) 0 = 1"
      by (subst Znth_sublist0[OF b]; rule lookup[OF b])
  qed
  show ?thesis unfolding SieveInitPrefix_def using len all by (simp del: Zlength_def add: Zlength_replace_Znth)
qed

lemma SieveInitPrefix_finish__sieve_invariants:
  assumes nb: "2 \<le> n" "n < next" "next \<le> n + 1" and prefix: "SieveInitPrefix n next vs"
  shows "SieveStage n 2 (replace_Znth (2 - 1) 1 (replace_Znth (1 - 1) 0 vs))"
proof -
  have next_eq: "next = n + 1" using nb by linarith
  have len: "Zlength vs = n" by (rule conjunct1[OF prefix[unfolded SieveInitPrefix_def]])
  have all: "list_all (\<lambda>v. v = 1) vs"
    using conjunct2[OF prefix[unfolded SieveInitPrefix_def]]
    by (simp only: next_eq add_diff_cancel_right' sublist_self[OF len[symmetric]])
  have oi: "\<forall>k. 0 \<le> k \<and> k < Zlength vs \<longrightarrow> Znth k vs 0 = 1"
    by (rule iffD1[OF Forall_Znth all])
  have one: "\<And>k. 0 \<le> k \<Longrightarrow> k < n \<Longrightarrow> Znth k vs 0 = 1"
  proof -
    fix k :: int
    assume "0 \<le> k" "k < n"
    then have b: "0 \<le> k \<and> k < Zlength vs" using len by simp
    show "Znth k vs 0 = 1" by (rule mp[OF spec[OF oi, of k] b])
  qed
  let ?w = "replace_Znth 1 1 (replace_Znth 0 0 vs)"
  have zero: "Znth 0 ?w 0 = 0"
    using nb len by (simp del: Zlength_def add: Znth_replace_Znth_Diff Znth_replace_Znth_Same Zlength_replace_Znth)
  have rest: "\<And>k. 2 \<le> k \<Longrightarrow> k \<le> n \<Longrightarrow> Znth (k - 1) ?w 0 = 1"
  proof -
    fix k :: int
    assume kb: "2 \<le> k" "k \<le> n"
    show "Znth (k - 1) ?w 0 = 1"
    proof (cases "k = 2")
      case True
      then show ?thesis using nb len by (simp del: Zlength_def add: Znth_replace_Znth_Same Zlength_replace_Znth)
    next
      case False
      have a: "Znth (k - 1) ?w 0 = Znth (k - 1) (replace_Znth 0 0 vs) 0"
        by (rule Znth_replace_Znth_Diff; use nb kb False len in \<open>simp del: Zlength_def add: Zlength_replace_Znth; linarith\<close>)
      have b: "Znth (k - 1) (replace_Znth 0 0 vs) 0 = Znth (k - 1) vs 0"
        by (rule Znth_replace_Znth_Diff; use nb kb len in linarith)
      show ?thesis using a b one[of "k - 1"] kb by simp
    qed
  qed
  show ?thesis unfolding SieveStage_def
  proof (intro conjI allI impI)
    show "Zlength (replace_Znth (2 - 1) 1 (replace_Znth (1 - 1) 0 vs)) = n"
      using len by (simp del: Zlength_def add: Zlength_replace_Znth)
    fix k :: int
    assume kb: "1 \<le> k \<and> k \<le> n"
    have none: "\<not> HasProperDivisorBelow 2 k" unfolding HasProperDivisorBelow_def by simp
    show "(k = 1 \<and> Znth (k - 1) (replace_Znth (2 - 1) 1 (replace_Znth (1 - 1) 0 vs)) 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow 2 k)
        (Znth (k - 1) (replace_Znth (2 - 1) 1 (replace_Znth (1 - 1) 0 vs)) 0))"
    proof (cases "k = 1")
      case True
      then show ?thesis using zero by simp
    next
      case False
      have b: "2 \<le> k" "k \<le> n" using kb False by linarith+
      show ?thesis using rest[OF b] none b unfolding ExactZeroOne_def by simp
    qed
  qed
qed

lemma SieveStage_mark_start__sieve_invariants:
  assumes "2 \<le> factor" "factor \<le> n" "SieveStage n factor vs"
  shows "SieveMarkState n factor (factor * 2) vs"
proof -
  have empty: "\<And>k. \<not> ProcessedMultiple factor (factor * 2) k"
    unfolding ProcessedMultiple_def by (simp add: mult.commute; linarith)
  show ?thesis using assms(3) unfolding SieveMarkState_def SieveStage_def
    by (simp add: empty)
qed

lemma ProcessedMultiple_step_except_current__sieve_invariants:
  assumes pos: "0 < factor" and dn: "factor dvd next" and neq: "k \<noteq> next"
  shows "ProcessedMultiple factor (next + factor) k \<longleftrightarrow> ProcessedMultiple factor next k"
proof -
  have gap: "factor dvd k \<Longrightarrow> next < k \<Longrightarrow> next + factor \<le> k"
  proof -
    assume dk: "factor dvd k" and nk: "next < k"
    obtain a where a: "next = factor * a" using dn unfolding dvd_def by blast
    obtain b where b: "k = factor * b" using dk unfolding dvd_def by blast
    have "a < b" using nk pos unfolding a b by simp
    then have "a + 1 \<le> b" by linarith
    then have "factor * (a + 1) \<le> factor * b" using pos by (intro mult_left_mono; linarith)
    then show "next + factor \<le> k" unfolding a b by (simp add: algebra_simps)
  qed
  show ?thesis unfolding ProcessedMultiple_def using gap pos neq by (auto; linarith)
qed

lemma SieveMarkState_step__sieve_invariants:
  assumes fb: "2 \<le> factor" "2 * factor \<le> next" "next \<le> n"
    and state: "SieveMarkState n factor next vs"
  shows "SieveMarkState n factor (next + factor) (replace_Znth (next - 1) 0 vs)"
proof -
  have dn: "factor dvd next" and len: "Zlength vs = n" and mark:
    "\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow>
      (k = 1 \<and> Znth (k - 1) vs 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow factor k \<or> ProcessedMultiple factor next k) (Znth (k - 1) vs 0))"
    using state unfolding SieveMarkState_def by blast+
  have nd: "factor dvd next + factor" using dn by simp
  have updated: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> n \<Longrightarrow>
      (k = 1 \<and> Znth (k - 1) (replace_Znth (next - 1) 0 vs) 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow factor k \<or> ProcessedMultiple factor (next + factor) k)
        (Znth (k - 1) (replace_Znth (next - 1) 0 vs) 0))"
  proof -
    fix k :: int
    assume kb: "1 \<le> k" "k \<le> n"
    show "(k = 1 \<and> Znth (k - 1) (replace_Znth (next - 1) 0 vs) 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow factor k \<or> ProcessedMultiple factor (next + factor) k)
        (Znth (k - 1) (replace_Znth (next - 1) 0 vs) 0))"
    proof (cases "k = next")
      case True
      have read: "Znth (next - 1) (replace_Znth (next - 1) 0 vs) 0 = 0"
        by (rule Znth_replace_Znth_Same; use fb len in linarith)
      show ?thesis using fb dn read unfolding True ExactZeroOne_def ProcessedMultiple_def by auto
    next
      case False
      have read: "Znth (k - 1) (replace_Znth (next - 1) 0 vs) 0 = Znth (k - 1) vs 0"
        by (rule Znth_replace_Znth_Diff; use fb kb len False in linarith)
      have eq: "ProcessedMultiple factor (next + factor) k \<longleftrightarrow> ProcessedMultiple factor next k"
        by (rule ProcessedMultiple_step_except_current__sieve_invariants[OF _ dn False]; use fb in linarith)
      note old = mp[OF spec[OF mark, of k] conjI[OF kb]]
      show ?thesis using old by (simp only: read eq)
    qed
  qed
  show ?thesis unfolding SieveMarkState_def using nd len updated by (simp del: Zlength_def add: Zlength_replace_Znth)
qed

lemma HasProperDivisorBelow_succ_at_mark_exit__sieve_invariants:
  assumes fb: "2 \<le> factor" and kn: "k < next"
  shows "HasProperDivisorBelow (factor + 1) k \<longleftrightarrow>
    HasProperDivisorBelow factor k \<or> ProcessedMultiple factor next k"
proof -
  have twice: "factor dvd k \<Longrightarrow> factor < k \<Longrightarrow> 2 * factor \<le> k"
  proof -
    assume dk: "factor dvd k" and fk: "factor < k"
    obtain q where q: "k = factor * q" using dk unfolding dvd_def by blast
    have "factor * 1 < factor * q" using fk q by simp
    then have "1 < q" using fb by simp
    then have "2 \<le> q" by linarith
    then have "factor * 2 \<le> factor * q" using fb by (intro mult_left_mono; linarith)
    then show "2 * factor \<le> k" unfolding q by (simp add: mult.commute)
  qed
  show ?thesis
  proof
    assume "HasProperDivisorBelow (factor + 1) k"
    then obtain d where db: "2 \<le> d" "d < factor + 1" "d < k" "d dvd k"
      unfolding HasProperDivisorBelow_def by blast
    show "HasProperDivisorBelow factor k \<or> ProcessedMultiple factor next k"
    proof (cases "d < factor")
      case True
      have "HasProperDivisorBelow factor k" unfolding HasProperDivisorBelow_def using db True by blast
      then show ?thesis by (rule disjI1)
    next
      case False
      have deq: "d = factor" using db False by linarith
      have fk: "factor < k" and dk: "factor dvd k" using db deq by simp_all
      have "ProcessedMultiple factor next k" unfolding ProcessedMultiple_def using twice[OF dk fk] kn dk by blast
      then show ?thesis by (rule disjI2)
    qed
  next
    assume "HasProperDivisorBelow factor k \<or> ProcessedMultiple factor next k"
    then show "HasProperDivisorBelow (factor + 1) k"
    proof
      assume "HasProperDivisorBelow factor k"
      then obtain d where db: "2 \<le> d" "d < factor" "d < k" "d dvd k"
        unfolding HasProperDivisorBelow_def by blast
      have "d < factor + 1" using db(2) by linarith
      then show ?thesis unfolding HasProperDivisorBelow_def using db by blast
    next
      assume "ProcessedMultiple factor next k"
      then have dk: "factor dvd k" and kb: "2 * factor \<le> k" unfolding ProcessedMultiple_def by blast+
      have fk: "factor < k" using kb fb by linarith
      show ?thesis unfolding HasProperDivisorBelow_def
        by (rule exI[where x=factor]; use fb dk fk in auto)
    qed
  qed
qed

lemma SieveMarkState_finish__sieve_invariants:
  assumes "2 \<le> factor" "n < next" "SieveMarkState n factor next vs"
  shows "SieveStage n (factor + 1) vs"
proof -
  have len: "Zlength vs = n" and mark:
    "\<forall>k. 1 \<le> k \<and> k \<le> n \<longrightarrow>
      (k = 1 \<and> Znth (k - 1) vs 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow factor k \<or> ProcessedMultiple factor next k) (Znth (k - 1) vs 0))"
    using assms(3) unfolding SieveMarkState_def by blast+
  show ?thesis unfolding SieveStage_def
  proof (intro conjI allI impI)
    show "Zlength vs = n" by fact
    fix k :: int
    assume kb: "1 \<le> k \<and> k \<le> n"
    have kn: "k < next" using kb assms(2) by linarith
    note eq = HasProperDivisorBelow_succ_at_mark_exit__sieve_invariants[OF assms(1) kn]
    note old = mp[OF spec[OF mark, of k] kb]
    show "(k = 1 \<and> Znth (k - 1) vs 0 = 0) \<or>
      (2 \<le> k \<and> ExactZeroOne (HasProperDivisorBelow (factor + 1) k) (Znth (k - 1) vs 0))"
      using old by (simp only: eq)
  qed
qed

lemma HasProperDivisorBelow_succ_absorbed__sieve_invariants:
  assumes bad: "HasProperDivisorBelow factor factor"
  shows "HasProperDivisorBelow (factor + 1) k \<longleftrightarrow> HasProperDivisorBelow factor k"
proof -
  obtain small where small: "2 \<le> small" "small < factor" "small dvd factor"
    using bad unfolding HasProperDivisorBelow_def by blast
  have trans: "factor dvd k \<Longrightarrow> small dvd k" using small(3) by (rule dvd_trans)
  show ?thesis
  proof
    assume "HasProperDivisorBelow (factor + 1) k"
    then obtain d where db: "2 \<le> d" "d < factor + 1" "d < k" "d dvd k"
      unfolding HasProperDivisorBelow_def by blast
    show "HasProperDivisorBelow factor k"
    proof (cases "d < factor")
      case True
      then show ?thesis unfolding HasProperDivisorBelow_def using db by blast
    next
      case False
      have deq: "d = factor" using db False by linarith
      have sd: "small dvd k" by (rule trans; use db deq in simp)
      have sk: "small < k" using small db deq by linarith
      show ?thesis unfolding HasProperDivisorBelow_def using small sk sd by blast
    qed
  next
    assume "HasProperDivisorBelow factor k"
    then obtain d where db: "2 \<le> d" "d < factor" "d < k" "d dvd k"
      unfolding HasProperDivisorBelow_def by blast
    have "d < factor + 1" using db by linarith
    then show "HasProperDivisorBelow (factor + 1) k" unfolding HasProperDivisorBelow_def using db by blast
  qed
qed

lemma SieveStage_skip_composite__sieve_invariants:
  assumes fb: "2 \<le> factor" "factor \<le> n"
    and notone: "Znth (factor - 1) vs 0 \<noteq> 1" and state: "SieveStage n factor vs"
  shows "SieveStage n (factor + 1) vs"
proof -
  have range: "1 \<le> factor \<and> factor \<le> n" using fb by linarith
  have point: "(factor = 1 \<and> Znth (factor - 1) vs 0 = 0) \<or>
    (2 \<le> factor \<and> ExactZeroOne (HasProperDivisorBelow factor factor) (Znth (factor - 1) vs 0))"
    by (rule mp[OF spec[OF conjunct2[OF state[unfolded SieveStage_def]], of factor] range])
  have bad: "HasProperDivisorBelow factor factor" using point fb notone unfolding ExactZeroOne_def by auto
  have eq: "\<And>k. HasProperDivisorBelow (factor + 1) k \<longleftrightarrow> HasProperDivisorBelow factor k"
    by (rule HasProperDivisorBelow_succ_absorbed__sieve_invariants[OF bad])
  show ?thesis using state unfolding SieveStage_def by (simp add: eq)
qed

end
