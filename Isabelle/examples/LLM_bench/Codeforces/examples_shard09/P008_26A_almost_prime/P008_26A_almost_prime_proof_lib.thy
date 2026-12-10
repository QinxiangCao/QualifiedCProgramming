theory P008_26A_almost_prime_proof_lib imports P008_26A_almost_prime_goal begin

lemma positive_multiple__almost_prime:
  fixes q x :: int
  assumes "2 \<le> q" "1 \<le> x"
  shows "q dvd x \<longleftrightarrow> (\<exists>k. 1 \<le> k \<and> x=q*k)"
proof
  assume "q dvd x"
  then obtain k where k: "x=q*k" unfolding dvd_def by blast
  have "0<q*k" using assms k by linarith
  then have "0<k" using assms(1) by (simp add: zero_less_mult_iff)
  then have k1: "1\<le>k" by linarith
  show "\<exists>k. 1 \<le> k \<and> x=q*k" using k k1 by blast
next
  assume "\<exists>k. 1 \<le> k \<and> x=q*k"
  then show "q dvd x" unfolding dvd_def by blast
qed

lemma prime_factor_characterization__almost_prime:
  fixes q :: int
  assumes "2 \<le> q"
  shows "(\<forall>a b. 2 \<le> a \<and> q=a*b \<longrightarrow> q\<le>a) \<longleftrightarrow> Znumtheory.prime q"
proof
  assume F: "\<forall>a b. 2 \<le> a \<and> q=a*b \<longrightarrow> q\<le>a"
  have gt: "1<q" using assms by linarith
  have nd: "\<forall>n. 1<n \<and> n<q \<longrightarrow> \<not>n dvd q"
  proof (intro allI impI notI)
    fix n assume N: "1<n \<and> n<q" and dvd: "n dvd q"
    obtain k where K: "q=n*k" using dvd unfolding dvd_def by blast
    have "2\<le>n" using N by linarith
    then have "q\<le>n" using F K by blast
    then show False using N by linarith
  qed
  have "Znumtheory.prime' q"
    unfolding Znumtheory.prime'_def using gt nd by blast
  then show "Znumtheory.prime q" using Znumtheory.prime_alt by blast
next
  assume P: "Znumtheory.prime q"
  show "\<forall>a b. 2 \<le> a \<and> q=a*b \<longrightarrow> q\<le>a"
  proof (intro allI impI)
    fix a b assume H: "2\<le>a \<and> q=a*b"
    have "a dvd q" using H unfolding dvd_def by blast
    then have "a=-1 \<or> a=1 \<or> a=q \<or> a=-q" by (rule Znumtheory.prime_divisors[OF P])
    then show "q\<le>a" using H assms by linarith
  qed
qed

lemma factor_exists__almost_prime:
  fixes p :: int
  assumes "2\<le>p"
  shows "\<exists>q k. 2\<le>q \<and> q\<le>p \<and> (\<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a) \<and> 1\<le>k \<and> p=q*k"
proof -
  have p0: "0\<le>p" using assms by linarith
  have "abs p\<noteq>1" using assms p0 by simp
  then obtain q where P: "prime q" "q dvd p" by (rule prime_factor_int)
  have q2: "2\<le>q" using P(1) by (rule prime_ge_2_int)
  have Q: "Znumtheory.prime q" using P(1) source_prime_integer by blast
  have "q\<le>p" using P(2) assms by (intro zdvd_imp_le) auto
  moreover obtain k where "1\<le>k" "p=q*k"
    using positive_multiple__almost_prime[OF q2] P(2) assms by auto
  ultimately show ?thesis using q2 Q prime_factor_characterization__almost_prime[OF q2] by blast
qed

lemma least_prime_divisor__almost_prime:
  fixes p :: int
  assumes "2\<le>p" "\<not>(\<forall>a b. 2\<le>a \<and> p=a*b \<longrightarrow> p\<le>a)"
  shows "\<exists>q k. 2\<le>q \<and> q<p \<and> (\<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a) \<and> 1\<le>k \<and> p=q*k"
proof -
  obtain q k where Q: "2\<le>q" "q\<le>p" "\<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a" "1\<le>k" "p=q*k"
    using factor_exists__almost_prime[OF assms(1)] by blast
  have ne: "q\<noteq>p"
  proof
    assume "q=p"
    then have "\<forall>a b. 2\<le>a \<and> p=a*b \<longrightarrow> p\<le>a" using Q(3) by simp
    then show False using assms(2) by contradiction
  qed
  have lt: "q<p" using Q(2) ne by linarith
  show ?thesis
    apply (rule exI[where x=q])
    apply (rule exI[where x=k])
    apply (intro conjI)
    subgoal by (fact Q(1))
    subgoal by (fact lt)
    subgoal by (fact Q(3))
    subgoal by (fact Q(4))
    subgoal by (fact Q(5))
    done
qed

lemma list_predicate_set__almost_prime:
  assumes A: "\<forall>q. ListMem q ps \<longrightarrow> P q"
    and B: "\<forall>q. P q \<longrightarrow> ListMem q ps"
  shows "set ps={q. P q}"
  using A B by (auto simp: ListMem_iff)

lemma set_list_predicate__almost_prime:
  assumes "set ps={q. P q}"
  shows "(\<forall>q. ListMem q ps \<longrightarrow> P q) \<and> (\<forall>q. P q \<longrightarrow> ListMem q ps)"
  using assms by (auto simp: ListMem_iff)

lemma sieve_list_entry__almost_prime:
  fixes p x :: int and F :: "int \<Rightarrow> bool" and ps :: "int list"
  assumes p2: "2\<le>p"
    and S: "set ps={q. ((2\<le>q \<and> q<p) \<and> F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k)}"
  shows "set ps={q. (2\<le>q \<and> F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<p)}"
proof -
  have impossible: "\<And>k. 1\<le>k \<Longrightarrow> x=p*k \<Longrightarrow> \<not>x<p"
  proof -
    fix k assume K: "1\<le>k" "x=p*k"
    have "p*1\<le>p*k" using K(1) p2 by (intro mult_left_mono) auto
    then show "\<not>x<p" using K(2) by simp
  qed
  show ?thesis using S impossible by auto
qed

lemma distinct_interval_bound__almost_prime:
  fixes ps :: "int list" and p :: int
  assumes "distinct ps" "2\<le>p" "set ps \<subseteq> {2..<p}"
  shows "Zlength ps \<le> p-2"
proof -
  have "card (set ps) \<le> card {2..<p}" using assms by (intro card_mono) auto
  then show ?thesis using assms by (simp add: distinct_card)
qed

lemma multiples_gap__almost_prime:
  fixes p m x t k :: int
  assumes "2\<le>p" "m=p*t" "x=p*k" "m\<le>x" "x<m+p"
  shows "x=m"
proof -
  have "t\<le>k" using assms by simp
  have "p*k<p*(t+1)" using assms by (simp add: algebra_simps)
  then have "k<t+1" using assms(1) by simp
  then have "k=t" using \<open>t\<le>k\<close> by linarith
  then show ?thesis using assms by simp
qed

lemma two_prime_list__almost_prime:
  fixes ps :: "int list" and x :: int
  assumes D: "distinct ps" and S: "set ps = {q. Znumtheory.prime q \<and> q dvd x}"
  shows "Zlength ps=2 \<longleftrightarrow> AlmostPrime x"
proof
  assume L: "Zlength ps=2"
  obtain p q where pq: "ps=[p,q]" using L by (auto simp: length_Suc_conv numeral_2_eq_2)
  show "AlmostPrime x" using D S unfolding pq AlmostPrime_def by auto
next
  assume "AlmostPrime x"
  then obtain p q where pq: "Znumtheory.prime p" "Znumtheory.prime q" "p\<noteq>q" "p dvd x" "q dvd x"
    "\<forall>r. Znumtheory.prime r \<longrightarrow> r dvd x \<longrightarrow> r=p \<or> r=q"
    unfolding AlmostPrime_def by blast
  have "set ps={p,q}" using S pq by auto
  then show "Zlength ps=2" using distinct_card[OF D] pq(3) by simp
qed

lemma sieve_list_step__almost_prime:
  fixes ps :: "int list" and p m x t :: int and F :: "int \<Rightarrow> bool"
  assumes p2: "2\<le>p" and mt: "m=p*t" and t1: "1\<le>t" and fp: "F p"
    and D: "distinct ps" and B: "Zlength ps\<le>p-1"
    and S: "set ps={q. (2\<le>q \<and> F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m)}"
  shows "\<exists>qs. distinct qs \<and>
    Zlength qs=(if x=m then Zlength ps+1 else Zlength ps) \<and> Zlength qs\<le>p-1 \<and>
    set qs={q. (2\<le>q \<and> F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)}"
proof (cases "x=m")
  case True
  have sub: "set ps\<subseteq>{2..<p}" using S True by auto
  have np: "p\<notin>set ps" using sub by auto
  have len: "Zlength ps\<le>p-2" by (rule distinct_interval_bound__almost_prime[OF D p2 sub])
  have eq: "insert p (set ps)={q. (2\<le>q \<and> F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)}"
    using S True p2 fp mt t1 by auto
  show ?thesis
    apply (rule exI[where x="p#ps"])
    using D np len eq True by auto
next
  case False
  have eq: "set ps={q. (2\<le>q \<and> F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)}"
  proof (rule set_eqI)
    fix q
    have gap: "q=p \<Longrightarrow> (\<exists>k. 1\<le>k \<and> x=q*k) \<Longrightarrow> x<m+p \<Longrightarrow> x<m"
    proof -
      assume qp: "q=p" and K: "\<exists>k. 1\<le>k \<and> x=q*k" and ub: "x<m+p"
      obtain k where xk: "x=p*k" using K qp by blast
      show "x<m"
      proof (rule ccontr)
        assume "\<not>x<m"
        then have "m\<le>x" by simp
        then have "x=m" using multiples_gap__almost_prime[OF p2 mt xk _ ub] by blast
        then show False using False by simp
      qed
    qed
    show "q\<in>set ps \<longleftrightarrow> q\<in>{q. (2\<le>q \<and> F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)}"
      using S gap p2 by auto
  qed
  show ?thesis apply (rule exI[where x=ps]) using D B eq False by auto
qed

lemma spec_step__almost_prime:
  fixes v cnt :: int
  assumes "1 \<le> v" "Spec (v - 1) cnt"
  shows "Spec v (if AlmostPrime v then cnt + 1 else cnt)"
proof -
  let ?A = "{x::int. 1 \<le> x \<and> x < v \<and> AlmostPrime x}"
  have fin: "finite ?A"
    by (rule finite_subset[of ?A "{1..<v}"]) auto
  have nv: "v \<notin> ?A" by simp
  have discrete: "\<And>x::int. x < v + 1 \<longleftrightarrow> x < v \<or> x = v"
    by presburger
  have cut: "\<And>x::int. x \<le> v \<Longrightarrow> x < v \<or> x = v"
    by presburger
  have eq: "{x::int. 1 \<le> x \<and> x < v + 1 \<and> AlmostPrime x} =
    (if AlmostPrime v then insert v ?A else ?A)"
    using assms(1) by (auto simp: discrete split: if_splits dest: cut)
  have cnt: "cnt = int (card ?A)"
    using assms(2) by (simp add: Spec_card)
  show ?thesis
    unfolding Spec_card eq using fin nv cnt by (auto simp: of_nat_Suc)
qed
end
