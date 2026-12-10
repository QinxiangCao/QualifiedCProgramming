theory integer_divide_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "HOL-Computational_Algebra.Primes"
begin

definition PrimeFactorization :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "PrimeFactorization original factors \<longleftrightarrow>
    list_all prime factors \<and> sorted factors \<and>
    foldr (*) factors 1 = original \<and>
    (\<forall>q. q \<in> set factors \<longleftrightarrow> prime q \<and> q dvd original)"

definition FactorizationProgress :: "int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "FactorizationProgress original factors remaining candidate \<longleftrightarrow>
    foldr (*) factors 1 * remaining = original \<and>
    list_all prime factors \<and> sorted factors \<and>
    list_all (\<lambda>factor. factor \<le> candidate) factors \<and>
    (\<forall>d. 2 \<le> d \<and> d < candidate \<longrightarrow> \<not> d dvd remaining)"

lemma prime_product_exceeds_length__progress_transitions:
  assumes "list_all prime factors"
  shows "Zlength factors < foldr (*) factors (1::int)"
  using assms
proof (induction factors)
  case Nil
  then show ?case by (simp add: Positional.Zlength_def)
next
  case (Cons a xs)
  have pa: "prime a" and ps: "list_all prime xs" using Cons.prems by simp_all
  have a: "2 \<le> a" using prime_ge_2_int[OF pa] .
  have ih: "Zlength xs < foldr (*) xs (1::int)" using Cons.IH[OF ps] .
  have nonneg: "0 \<le> Zlength xs" by (simp add: Positional.Zlength_def)
  have prod: "2 * foldr (*) xs (1::int) \<le> a * foldr (*) xs 1"
    using mult_right_mono[OF a, of "foldr (*) xs 1"] ih nonneg by linarith
  show ?case using ih nonneg prod by (simp add: Positional.Zlength_def; linarith)
qed

lemma fold_right_mul_snoc__progress_transitions:
  "foldr (*) (factors @ [factor]) (1::int) = foldr (*) factors 1 * factor"
  by (induction factors) (simp_all add: algebra_simps)

lemma sorted_snoc_le__progress_transitions:
  assumes "sorted factors" "list_all (\<lambda>x. x \<le> factor) factors"
  shows "sorted (factors @ [factor])"
  using assms by (simp add: sorted_append list_all_iff)

lemma factorization_progress_room__progress_transitions:
  assumes "2 \<le> candidate" "candidate \<le> remaining"
    "FactorizationProgress original factors remaining candidate"
  shows "Zlength factors + 1 < original"
proof -
  have product: "foldr (*) factors (1::int) * remaining = original"
    and primes: "list_all prime factors"
    using assms(3) unfolding FactorizationProgress_def by auto
  have lower: "Zlength factors < foldr (*) factors (1::int)"
    by (rule prime_product_exceeds_length__progress_transitions[OF primes])
  have nonneg: "0 \<le> Zlength factors" by (simp add: Positional.Zlength_def)
  have "foldr (*) factors (1::int) * 2 \<le> foldr (*) factors 1 * remaining"
    using mult_left_mono[of 2 remaining "foldr (*) factors 1"] assms(1,2) lower nonneg by linarith
  then show ?thesis using lower nonneg product by linarith
qed

lemma factorization_progress_extract__progress_transitions:
  assumes rem: "1 \<le> remaining" and cand: "2 \<le> candidate"
    and bound: "candidate \<le> remaining" and mod: "zrem remaining candidate = 0"
    and progress: "FactorizationProgress original factors remaining candidate"
  shows "FactorizationProgress original (factors @ [candidate])
      (zquot remaining candidate) candidate \<and>
    (zquot remaining candidate = 1 \<or> candidate \<le> zquot remaining candidate)"
proof -
  have product: "foldr (*) factors (1::int) * remaining = original"
    and primes: "list_all prime factors" and order: "sorted factors"
    and bounds: "list_all (\<lambda>x. x \<le> candidate) factors"
    and excluded: "\<forall>d. 2 \<le> d \<and> d < candidate \<longrightarrow> \<not> d dvd remaining"
    using progress unfolding FactorizationProgress_def by auto
  have exact: "remaining = candidate * zquot remaining candidate"
    using zquot_rem_recompose[of remaining candidate] mod by (simp add: mult.commute)
  have prime_candidate: "prime candidate"
    unfolding prime_int_iff'
  proof (intro conjI ballI notI)
    show "1 < candidate" using cand by linarith
    fix d assume d: "d \<in> {2..<candidate}" and dc: "d dvd candidate"
    have "candidate dvd remaining" by (rule dvdI[where k="zquot remaining candidate"]) (rule exact)
    then have "d dvd remaining" by (rule dvd_trans[OF dc])
    moreover have "\<not> d dvd remaining" using excluded d by auto
    ultimately show False by contradiction
  qed
  have positive: "1 \<le> zquot remaining candidate"
  proof -
    have "0 < candidate" using cand by linarith
    have "0 < candidate * zquot remaining candidate" using exact rem by linarith
    then have "0 < zquot remaining candidate" using \<open>0 < candidate\<close> by (simp add: zero_less_mult_iff)
    then show ?thesis by linarith
  qed
  have cases: "zquot remaining candidate = 1 \<or> candidate \<le> zquot remaining candidate"
  proof (cases "zquot remaining candidate = 1")
    case True then show ?thesis by simp
  next
    case False
    have ge: "2 \<le> zquot remaining candidate" using positive False by linarith
    have "\<not> zquot remaining candidate < candidate"
    proof
      assume lt: "zquot remaining candidate < candidate"
      have "\<not> zquot remaining candidate dvd remaining" using excluded ge lt by blast
      moreover have "zquot remaining candidate dvd remaining"
        by (rule dvdI[where k=candidate]) (use exact in \<open>simp add: mult.commute\<close>)
      ultimately show False by contradiction
    qed
    then show ?thesis by linarith
  qed
  have next_product: "foldr (*) (factors @ [candidate]) (1::int) * zquot remaining candidate = original"
  proof -
    have "foldr (*) (factors @ [candidate]) (1::int) * zquot remaining candidate =
      foldr (*) factors 1 * (candidate * zquot remaining candidate)"
      by (subst fold_right_mul_snoc__progress_transitions) (simp only: mult.assoc)
    also have "... = foldr (*) factors 1 * remaining" by (simp only: exact[symmetric])
    also have "... = original" by (rule product)
    finally show ?thesis .
  qed
  have next_primes: "list_all prime (factors @ [candidate])" using primes prime_candidate by simp
  have next_order: "sorted (factors @ [candidate])"
    by (rule sorted_snoc_le__progress_transitions[OF order bounds])
  have next_bounds: "list_all (\<lambda>x. x \<le> candidate) (factors @ [candidate])" using bounds by simp
  have next_excluded: "\<forall>d. 2 \<le> d \<and> d < candidate \<longrightarrow> \<not> d dvd zquot remaining candidate"
  proof (intro allI impI notI)
    fix d assume range: "2 \<le> d \<and> d < candidate" and divides: "d dvd zquot remaining candidate"
    have "d dvd candidate * zquot remaining candidate" using divides by simp
    then have "d dvd remaining" using exact by simp
    moreover have "\<not> d dvd remaining" using excluded range by blast
    ultimately show False by contradiction
  qed
  show ?thesis using next_product next_primes next_order next_bounds next_excluded cases
    unfolding FactorizationProgress_def by blast
qed

lemma factorization_progress_advance__progress_transitions:
  assumes cand: "2 \<le> candidate" and mod: "zrem remaining candidate \<noteq> 0"
    and progress: "FactorizationProgress original factors remaining candidate"
  shows "FactorizationProgress original factors remaining (candidate + 1)"
proof -
  have product: "foldr (*) factors (1::int) * remaining = original"
    and primes: "list_all prime factors" and order: "sorted factors"
    and bounds: "list_all (\<lambda>x. x \<le> candidate) factors"
    and excluded: "\<forall>d. 2 \<le> d \<and> d < candidate \<longrightarrow> \<not> d dvd remaining"
    using progress unfolding FactorizationProgress_def by auto
  have next_bounds: "list_all (\<lambda>x. x \<le> candidate + 1) factors"
    using bounds unfolding list_all_iff by force
  have notdiv: "\<not> candidate dvd remaining"
    using mod by (auto simp: zrem_def signed_modulo_int_eq_modulo_int)
  have next_excluded: "\<forall>d. 2 \<le> d \<and> d < candidate + 1 \<longrightarrow> \<not> d dvd remaining"
  proof (intro allI impI)
    fix d assume range: "2 \<le> d \<and> d < candidate + 1"
    show "\<not> d dvd remaining"
    proof (cases "d = candidate")
      case True then show ?thesis using notdiv by simp
    next
      case False
      have "2 \<le> d \<and> d < candidate" using range False by linarith
      then show ?thesis using excluded by blast
    qed
  qed
  show ?thesis using product primes order next_bounds next_excluded unfolding FactorizationProgress_def by blast
qed

lemma prime_divides_factor_product_iff_in__final_result:
  assumes q: "prime q" and factors: "list_all prime factors"
  shows "q dvd foldr (*) factors (1::int) \<longleftrightarrow> q \<in> set factors"
  using factors
proof (induction factors)
  case Nil
  have "\<not> q dvd (1::int)" using q prime_ge_2_int[OF q] by auto
  then show ?case by simp
next
  case (Cons a xs)
  have pa: "prime a" and ps: "list_all prime xs" using Cons.prems by simp_all
  have same: "q dvd a \<longleftrightarrow> q = a"
  proof
    assume divides: "q dvd a"
    have qa: "1 < a \<and> (\<forall>m. 0 \<le> m \<and> m dvd a \<longrightarrow> m = 1 \<or> m = a)"
      using prime_int_iff[of a] pa by (rule iffD1)
    have qnonneg: "0 \<le> q" using prime_ge_2_int[OF q] by linarith
    have "q = 1 \<or> q = a" using qa[THEN conjunct2, THEN spec, of q] qnonneg divides by blast
    then show "q = a" using prime_ge_2_int[OF q] by linarith
  next
    assume "q = a" then show "q dvd a" by simp
  qed
  show ?case using Cons.IH[OF ps] q same by (simp add: prime_dvd_mult_iff)
qed

lemma factorization_progress_complete__final_result:
  assumes positive: "1 \<le> remaining" and finished: "remaining = 1 \<or> remaining < candidate"
    and progress: "FactorizationProgress original factors remaining candidate"
  shows "PrimeFactorization original factors"
proof -
  have product: "foldr (*) factors (1::int) * remaining = original"
    and primes: "list_all prime factors" and order: "sorted factors"
    and excluded: "\<forall>d. 2 \<le> d \<and> d < candidate \<longrightarrow> \<not> d dvd remaining"
    using progress unfolding FactorizationProgress_def by auto
  have one: "remaining = 1"
  proof (rule ccontr)
    assume "remaining \<noteq> 1"
    have "2 \<le> remaining \<and> remaining < candidate" using positive finished \<open>remaining \<noteq> 1\<close> by linarith
    then have "\<not> remaining dvd remaining" using excluded by blast
    then show False by simp
  qed
  have product': "foldr (*) factors (1::int) = original" using product one by simp
  have members: "\<forall>q. q \<in> set factors \<longleftrightarrow> prime q \<and> q dvd original"
  proof
    fix q
    have "q \<in> set factors \<Longrightarrow> prime q" using primes by (simp add: list_all_iff)
    moreover have "prime q \<Longrightarrow> q dvd original \<longleftrightarrow> q \<in> set factors"
      using prime_divides_factor_product_iff_in__final_result[OF _ primes, of q] product' by simp
    ultimately show "q \<in> set factors \<longleftrightarrow> prime q \<and> q dvd original" by blast
  qed
  show ?thesis using primes order product' members unfolding PrimeFactorization_def by blast
qed

end
