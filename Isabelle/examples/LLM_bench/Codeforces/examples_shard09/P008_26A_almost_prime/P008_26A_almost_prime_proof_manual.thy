theory P008_26A_almost_prime_proof_manual
  imports P008_26A_almost_prime_goal P008_26A_almost_prime_proof_auto

  P008_26A_almost_prime_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P008_26A_almost_prime_goal.P008_26A_almost_prime_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("In", "List.ListMem"), ("NoDup", "List.distinct")]\<close>

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (auto simp: ArrayLibCore.repeat_Z_def Znth_repeat List.ListMem_iff intro!: exI[where x="[]"])

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  by (simp add: ArrayLibCore.repeat_Z_def)

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n cs p x
  proof -
    have pe: "p=n+1" using H(1,5) by linarith
    obtain ps where L: "Zlength ps=Znth x cs 0" and D: "distinct ps"
      and A: "\<forall>q. ListMem q ps \<longrightarrow> ((2\<le>q \<and> q<p) \<and> (\<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a)) \<and> (\<exists>k. 1\<le>k \<and> x=q*k)"
      and B: "\<forall>q. ((2\<le>q \<and> q<p) \<and> (\<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a)) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<longrightarrow> ListMem q ps"
      and bounds: "0\<le>Znth x cs 0" "Znth x cs 0\<le>p-2"
      using H(7)[rule_format, OF H(8)] by blast
    have S: "set ps={q. Znumtheory.prime q \<and> q dvd x}"
    proof (rule set_eqI)
      fix q
      show "q\<in>set ps \<longleftrightarrow> q\<in>{q. Znumtheory.prime q \<and> q dvd x}"
      proof
        assume "q\<in>set ps"
        then have aq: "2\<le>q" "\<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a" "\<exists>k. 1\<le>k \<and> x=q*k"
          using A by (auto simp: ListMem_iff)
        show "q\<in>{q. Znumtheory.prime q \<and> q dvd x}"
          using aq prime_factor_characterization__almost_prime[OF aq(1)]
          unfolding dvd_def by auto
      next
        assume "q\<in>{q. Znumtheory.prime q \<and> q dvd x}"
        then have pq: "Znumtheory.prime q" "q dvd x" by auto
        have q2: "2\<le>q" using pq(1) by (rule Znumtheory.prime_ge_2)
        have qx: "q\<le>x" using pq(2) H(8) by (intro zdvd_imp_le) auto
        have "q<p" using qx H(8) pe by linarith
        then show "q\<in>set ps" using B q2 pq H(8)
          prime_factor_characterization__almost_prime[OF q2]
          positive_multiple__almost_prime[OF q2] by (auto simp: ListMem_iff)
      qed
    qed
    have "Znth x cs 0=2 \<longleftrightarrow> AlmostPrime x"
      using two_prime_list__almost_prime[OF D S] by (simp only: L)
    then show ?thesis using bounds pe by auto
  qed
  done

lemma proof_of_solver_entail_wit_5_1_split_goal_1: "vc.solver_entail_wit_5_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n_pre counts_2 t p m x
  proof -
    have xm: "x < m" using H by linarith
    note row = H(12)[THEN spec[where x=x], THEN mp, OF H(13)]
    have cut: "(q < p \<or> q=p \<and> x<m) \<longleftrightarrow> q < p+1" for q :: int
      using xm by linarith
    show ?thesis using row by (simp add: cut ac_simps)
  qed
  done

lemma legacy_solver_entail_wit_6_split_goal_1__retired:
  "(\<forall> (n_pre::int) (counts_2::(int list)).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 3000) \<longrightarrow>
      ((Zlength counts_2) = 3005) \<longrightarrow>
      (\<forall> x_2::int. (((1 <= x_2) & (x_2 <= n_pre)) \<longrightarrow> (((0 <= (Znth x_2 counts_2 0)) & ((Znth x_2 counts_2 0) <= (n_pre - 1))) & ((((Znth x_2 counts_2 0) = 2) & (AlmostPrime x_2)) | (((Znth x_2 counts_2 0) ~= 2) & ~((AlmostPrime x_2))))))) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n_pre)) \<longrightarrow> (((0 <= (Znth x counts_2 0)) & ((Znth x counts_2 0) <= (n_pre - 1))) & ((((Znth x counts_2 0) = 2) & (AlmostPrime x)) | (((Znth x counts_2 0) ~= 2) & ~((AlmostPrime x)))))))))"
  by blast

lemma proof_of_solver_entail_wit_6_split_goal_1: "vc.solver_entail_wit_6_split_goal_1"
  proof -
  have empty: "{x::int. 1 \<le> x \<and> x < 1 \<and> AlmostPrime x} = {}"
    by (rule set_eqI; auto; linarith)
  show ?thesis by (simp add: Spec_card empty)
qed

lemma proof_of_solver_entail_wit_7_1_split_goal_1: "vc.solver_entail_wit_7_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n counts v cnt
  proof -
    have ap: "AlmostPrime v" using H(11)[rule_format, of v] H(1,2,5) by blast
    show ?thesis using spec_step__almost_prime[OF H(5) H(9)] ap by simp
  qed
  done

lemma proof_of_solver_entail_wit_7_2_split_goal_1: "vc.solver_entail_wit_7_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n counts v cnt
  proof -
    have ap: "\<not> AlmostPrime v" using H(11)[rule_format, of v] H(1,2,5) by blast
    show ?thesis using spec_step__almost_prime[OF H(5) H(9)] ap by simp
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n counts v cnt
  proof -
    have eq: "v - 1 = n" using H(1,5) by linarith
    show ?thesis using H(8) eq by simp
  qed
  done

lemma proof_of_solver_entail_wit_1 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n_pre
  proof -
    note S1 = proof_of_solver_entail_wit_1_split_goal_1[ rule_format (no_asm), OF H(1) H(2)]
    note S2 = proof_of_solver_entail_wit_1_split_goal_2[ rule_format (no_asm), OF H(1) H(2)]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_2 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for n cs p
  proof -
    let ?F = "\<lambda>q::int. \<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a"
    have F: "?F p"
    proof (rule ccontr)
      assume nf: "\<not>?F p"
      obtain q k where qk: "2\<le>q" "q<p" "?F q" "1\<le>k" "p=q*k"
        using least_prime_divisor__almost_prime[OF H(5) nf] by blast
      have pr: "1\<le>p \<and> p\<le>n" using H(2,5) by linarith
      note OP = H(8)[rule_format (no_asm), OF pr]
      obtain ps where LP: "Zlength ps=Znth p cs 0"
        and complete: "\<forall>q. ((2\<le>q \<and> q<p) \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> p=q*k) \<longrightarrow> ListMem q ps"
        using OP by blast
      have z: "Zlength ps=0" using LP by (simp only: H(1))
      have nil: "ps=[]" using z by simp
      have eligibility: "((2\<le>q \<and> q<p) \<and> ?F q) \<and> (\<exists>j. 1\<le>j \<and> p=q*j)"
        apply (intro conjI)
        subgoal by (fact qk(1))
        subgoal by (fact qk(2))
        subgoal by (fact qk(3))
        apply (rule exI[where x=k])
        apply (intro conjI)
        subgoal by (fact qk(4))
        subgoal by (fact qk(5))
        done
      have "ListMem q ps" by (rule complete[rule_format (no_asm), OF eligibility])
      then show False by (simp add: nil ListMem_iff)
    qed
    have I: "\<forall>x. 1\<le>x \<and> x\<le>n \<longrightarrow> (0\<le>Znth x cs 0 \<and> Znth x cs 0\<le>p-1) \<and>
      (\<exists>ps. Zlength ps=Znth x cs 0 \<and> distinct ps \<and>
       (\<forall>q. ListMem q ps \<longrightarrow> (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<p)) \<and>
       (\<forall>q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<p) \<longrightarrow> ListMem q ps))"
    proof (intro allI impI)
      fix x assume X: "1\<le>x \<and> x\<le>n"
      note O = H(8)[rule_format (no_asm), OF X]
      obtain ps where L: "Zlength ps=Znth x cs 0" and D: "distinct ps"
        and A: "\<forall>q. ListMem q ps \<longrightarrow> ((2\<le>q \<and> q<p) \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k)"
        and B: "\<forall>q. ((2\<le>q \<and> q<p) \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<longrightarrow> ListMem q ps"
        and low: "0\<le>Znth x cs 0" and old_high: "Znth x cs 0\<le>p-2"
        using O by blast
      have S: "set ps={q. ((2\<le>q \<and> q<p) \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k)}"
        by (rule list_predicate_set__almost_prime[OF A B])
      have NS: "set ps={q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<p)}"
        by (rule sieve_list_entry__almost_prime[OF H(5) S])
      note members = set_list_predicate__almost_prime[OF NS]
      have high: "Znth x cs 0\<le>p-1" using old_high by linarith
      show "(0\<le>Znth x cs 0 \<and> Znth x cs 0\<le>p-1) \<and> (\<exists>ps. Zlength ps=Znth x cs 0 \<and> distinct ps \<and> (\<forall>q. ListMem q ps \<longrightarrow> (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<p)) \<and> (\<forall>q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<p) \<longrightarrow> ListMem q ps))"
        apply (intro conjI)
        subgoal by (fact low)
        subgoal by (fact high)
        apply (rule exI[where x=ps])
        apply (intro conjI)
        subgoal by (fact L)
        subgoal by (fact D)
        subgoal by (rule conjunct1[OF members])
        subgoal by (rule conjunct2[OF members])
        done
    qed
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=cs])
      apply (rule exI[where x=1])
      using H(2,3,4,5,6,7) F I by (auto simp: conj_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_3 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for n cs t p m
  proof -
    let ?F = "\<lambda>q::int. \<forall>a b. 2\<le>a \<and> q=a*b \<longrightarrow> q\<le>a"
    let ?cs = "replace_Znth m (Znth m cs 0+1) cs"
    have ml: "0\<le>m" "m<Zlength cs" using H(1,3,4,7,11) by linarith+
    have len: "Zlength ?cs=3005"
      using H(11) by (simp add: replace_Znth_def replace_nth_def)
    have I: "\<forall>x. 1\<le>x \<and> x\<le>n \<longrightarrow> (0\<le>Znth x ?cs 0 \<and> Znth x ?cs 0\<le>p-1) \<and>
      (\<exists>ps. Zlength ps=Znth x ?cs 0 \<and> distinct ps \<and>
       (\<forall>q. ListMem q ps \<longrightarrow> (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)) \<and>
       (\<forall>q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p) \<longrightarrow> ListMem q ps))"
    proof (intro allI impI)
      fix x assume X: "1\<le>x \<and> x\<le>n"
      obtain ps where L: "Zlength ps=Znth x cs 0" and D: "distinct ps"
        and A0: "\<forall>q. ListMem q ps \<longrightarrow> ((2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k)) \<and> (q<p \<or> q=p \<and> x<m)"
        and B0: "\<forall>q. ((2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k)) \<and> (q<p \<or> q=p \<and> x<m) \<longrightarrow> ListMem q ps"
        and bounds: "0\<le>Znth x cs 0" "Znth x cs 0\<le>p-1"
      proof -
        from H(12)[rule_format (no_asm), OF X] show thesis
          by (elim exE conjE) (rule that; assumption)
      qed
      have A: "\<forall>q. ListMem q ps \<longrightarrow> (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m)"
        using A0 by (simp only: conj_assoc)
      have B: "\<forall>q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m) \<longrightarrow> ListMem q ps"
        using B0 by (simp only: conj_assoc)
      have S: "set ps={q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m)}"
        by (rule list_predicate_set__almost_prime[OF A B])
      have pb: "Zlength ps\<le>p-1" using bounds(2) by (simp only: L)
      obtain qs where Q: "distinct qs"
        "Zlength qs=(if x=m then Zlength ps+1 else Zlength ps)"
        "Zlength qs\<le>p-1"
        "set qs={q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)}"
      proof -
        from sieve_list_step__almost_prime[OF H(4) H(10) H(9) H(6) D pb S] show thesis
          by (elim exE conjE) (rule that; assumption)
      qed
      have xl: "0\<le>x" "x<Zlength cs" using X H(3,11) by linarith+
      have R: "Znth x ?cs 0=(if x=m then Znth x cs 0+1 else Znth x cs 0)"
      proof (cases "x=m")
        case True
        then show ?thesis using Znth_replace_Znth_Same[OF ml, where v="Znth m cs 0+1" and d=0] by simp
      next
        case False
        have "Znth x ?cs 0=Znth x cs 0"
          by (rule Znth_replace_Znth_Diff[OF ml xl]) (use False in auto)
        then show ?thesis using False by simp
      qed
      have LQ: "Zlength qs=Znth x ?cs 0" using Q(2) by (simp only: L R)
      have low: "0\<le>Znth x ?cs 0" using R bounds by auto
      have high: "Znth x ?cs 0\<le>p-1" using Q(3) by (simp only: LQ)
      have members: "(\<forall>q. ListMem q qs \<longrightarrow> (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)) \<and>
        (\<forall>q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p) \<longrightarrow> ListMem q qs)"
        by (rule set_list_predicate__almost_prime[OF Q(4)])
      show "(0\<le>Znth x ?cs 0 \<and> Znth x ?cs 0\<le>p-1) \<and> (\<exists>ps. Zlength ps=Znth x ?cs 0 \<and> distinct ps \<and> (\<forall>q. ListMem q ps \<longrightarrow> (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p)) \<and> (\<forall>q. (2\<le>q \<and> ?F q) \<and> (\<exists>k. 1\<le>k \<and> x=q*k) \<and> (q<p \<or> q=p \<and> x<m+p) \<longrightarrow> ListMem q ps))"
        apply (intro conjI)
        subgoal by (fact low)
        subgoal by (fact high)
        apply (rule exI[where x=qs])
        apply (intro conjI)
        subgoal by (fact LQ)
        subgoal by (fact Q(1))
        subgoal by (rule conjunct1[OF members])
        subgoal by (rule conjunct2[OF members])
        done
    qed
    have arith1: "p\<le>m+p" using H(4,7) by linarith
    have arith2: "m+p\<le>n+p" using H(1) by linarith
    have arith3: "1\<le>t+1" using H(9) by linarith
    have arith4: "m+p=p*(t+1)" using H(10) by (simp add: algebra_simps)
    note arith = arith1 arith2 arith3 arith4
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="?cs"])
      apply (rule exI[where x="t+1"])
      using H(2,3,4,5,6) arith len I by (auto simp: conj_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_4 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n cs p
  proof -
    have I: "\<forall>x. 1\<le>x \<and> x\<le>n \<longrightarrow> (0\<le>Znth x cs 0 \<and> Znth x cs 0\<le>n-1) \<and> ((Znth x cs 0=2 \<and> AlmostPrime x) \<or> (Znth x cs 0\<noteq>2 \<and> \<not>AlmostPrime x))"
    proof (intro allI impI)
      fix x assume X: "1\<le>x \<and> x\<le>n"
      show "(0\<le>Znth x cs 0 \<and> Znth x cs 0\<le>n-1) \<and> ((Znth x cs 0=2 \<and> AlmostPrime x) \<or> (Znth x cs 0\<noteq>2 \<and> \<not>AlmostPrime x))"
        by (rule proof_of_solver_entail_wit_4_split_goal_1[ rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) X])
    qed
    show ?thesis using I
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_5_1 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n_pre counts_2 t p m
  proof -
    note S = proof_of_solver_entail_wit_5_1_split_goal_1[
      rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_5_2_split_goal_1: "vc.solver_entail_wit_5_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n counts p x
  proof -
    let ?F = "\<lambda>q::int. \<forall>a b. 2 \<le> a \<and> q = a * b \<longrightarrow> q \<le> a"
    have pr: "1 \<le> p \<and> p \<le> n" using H(2,5) by linarith
    obtain ps where L: "Zlength ps = Znth p counts 0"
      and A: "\<forall>q. ListMem q ps \<longrightarrow> ((2 \<le> q \<and> q < p) \<and> ?F q) \<and> (\<exists>k. 1 \<le> k \<and> p = q * k)"
      using H(8)[rule_format (no_asm), OF pr] by blast
    have nonempty: "ps \<noteq> []" using L H(1) by auto
    then obtain q where member: "q \<in> set ps" by (cases ps) auto
    obtain k where factor: "2 \<le> q" "q < p" "p = q * k"
      using A member by (auto simp: ListMem_iff)
    have composite: "\<not> ?F p"
    proof
      assume prime: "?F p"
      have "p \<le> q" using prime factor(1,3) by blast
      then show False using factor(2) by linarith
    qed
    have cut: "(q < p + 1 \<and> ?F q) \<longleftrightarrow> (q < p \<and> ?F q)" for q
    proof (cases "q = p")
      case True
      then show ?thesis using composite by simp
    next
      case False
      have index_cut: "q < p + 1 \<longleftrightarrow> q < p" using False by linarith
      show ?thesis by (simp only: index_cut)
    qed
    have eligibility: "((2 \<le> q \<and> q < p + 1) \<and> ?F q) \<longleftrightarrow>
        ((2 \<le> q \<and> q < p) \<and> ?F q)" for q
      using cut[of q] by blast
    note old_row = H(8)[rule_format (no_asm), OF H(9)]
    have upper: "Znth x counts 0 \<le> (p + 1) - 2" using old_row by linarith
    show ?thesis using old_row upper
      by (simp only: eligibility; blast)
  qed
  done

lemma proof_of_solver_entail_wit_5_2 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_5_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_5_2_split_goal_1[rule_format (no_asm), OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_solver_entail_wit_6 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_6_split_goal_1[rule_format (no_asm), OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_solver_entail_wit_7_1 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_7_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_7_1_split_goal_1[ rule_format (no_asm), OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_solver_entail_wit_7_2 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_entail_wit_7_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_7_2_split_goal_1[ rule_format (no_asm), OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_solver_return_wit_1 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_return_wit_1_split_goal_1[ rule_format (no_asm), OF H]
    by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

end

end
