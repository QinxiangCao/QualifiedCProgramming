theory coin_change_proof_lib imports coin_change_goal begin

lemma sep_comm__all:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P Q =
   DerivedNamesSig.sepcon FunAssertion.SL.join Q P"
  unfolding DerivedNamesSig.sepcon_def
  by (auto intro: FunAssertion.SL.join_comm)

lemma sep_assoc__all:
  "DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join P Q) R =
   DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.sepcon FunAssertion.SL.join Q R)"
proof -
  let ?J = FunAssertion.SL.join
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix m
    assume "m \<in> DerivedNamesSig.sepcon ?J (DerivedNamesSig.sepcon ?J P Q) R"
    then obtain ab c a b where A: "?J ab c m" "?J a b ab" "a\<in>P" "b\<in>Q" "c\<in>R"
      unfolding DerivedNamesSig.sepcon_def by blast
    obtain bc where B: "?J b c bc" "?J a bc m"
      using FunAssertion.SL.join_assoc[OF A(2,1)] by blast
    show "m \<in> DerivedNamesSig.sepcon ?J P (DerivedNamesSig.sepcon ?J Q R)"
      using A(3,4,5) B unfolding DerivedNamesSig.sepcon_def by blast
  next
    fix m
    assume "m \<in> DerivedNamesSig.sepcon ?J P (DerivedNamesSig.sepcon ?J Q R)"
    then obtain a bc b c where A: "?J a bc m" "?J b c bc" "a\<in>P" "b\<in>Q" "c\<in>R"
      unfolding DerivedNamesSig.sepcon_def by blast
    have X: "?J c b bc" "?J bc a m"
      using A(1,2) FunAssertion.SL.join_comm by blast+
    obtain ba where B: "?J b a ba" "?J c ba m"
      using FunAssertion.SL.join_assoc[OF X] by blast
    have Y: "?J a b ba" "?J ba c m"
      using B FunAssertion.SL.join_comm by blast+
    show "m \<in> DerivedNamesSig.sepcon ?J (DerivedNamesSig.sepcon ?J P Q) R"
      using A(3,4,5) Y unfolding DerivedNamesSig.sepcon_def by blast
  qed
qed

lemma sep_left_comm__all:
  "DerivedNamesSig.sepcon FunAssertion.SL.join P
      (DerivedNamesSig.sepcon FunAssertion.SL.join Q R) =
   DerivedNamesSig.sepcon FunAssertion.SL.join Q
      (DerivedNamesSig.sepcon FunAssertion.SL.join P R)"
  by (simp only: sep_assoc__all[symmetric] sep_comm__all[of P Q])

lemma progress_zero_step__all:
  assumes C: "0<coin" and CJ: "coin\<le>j" and JA: "j\<le>amount"
    and ZERO: "Znth (j-coin) dp 0=0"
    and OLD: "DpCoinInnerProgress prev coin dp j amount"
  shows "DpCoinInnerProgress prev coin dp (j+1) amount"
proof -
  have BOOL: "list_all (\<lambda>f. f=0 \<or> f=1) dp"
    and BEFORE: "\<forall>k. 0\<le>k \<and> k<j \<longrightarrow> (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount (prev@[coin]) k)"
    and AFTER: "\<forall>k. j\<le>k \<and> k<amount+1 \<longrightarrow> (Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount prev k)"
    using OLD unfolding DpCoinInnerProgress_def by blast+
  have LOW: "0\<le>j-coin \<and> j-coin<j" using C CJ by linarith
  have NR: "\<not>ReachableAmount (prev@[coin]) (j-coin)"
    using BEFORE[rule_format, OF LOW] ZERO by simp
  have CURRENT: "Znth j dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount (prev@[coin]) j"
  proof
    assume NZ: "Znth j dp 0\<noteq>0"
    have B: "j\<le>j \<and> j<amount+1" using JA by linarith
    have R: "ReachableAmount prev j" using AFTER[rule_format, OF B] NZ by simp
    show "ReachableAmount (prev@[coin]) j" by (rule ReachableAmount_app_l[OF R])
  next
    assume R: "ReachableAmount (prev@[coin]) j"
    have P: "ReachableAmount prev j"
      using ReachableAmount_app_single_inv[OF C R] NR by blast
    have B: "j\<le>j \<and> j<amount+1" using JA by linarith
    show "Znth j dp 0\<noteq>0" using AFTER[rule_format, OF B] P by simp
  qed
  have FIRST: "Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount (prev@[coin]) k"
    if K: "0\<le>k \<and> k<j+1" for k
  proof (cases "k=j")
    case True then show ?thesis using CURRENT by simp
  next
    case False
    have B: "0\<le>k \<and> k<j" using K False by linarith
    show ?thesis by (rule BEFORE[rule_format, OF B])
  qed
  have LAST: "Znth k dp 0\<noteq>0 \<longleftrightarrow> ReachableAmount prev k"
    if K: "j+1\<le>k \<and> k<amount+1" for k
  proof -
    have B: "j\<le>k \<and> k<amount+1" using K by linarith
    show ?thesis by (rule AFTER[rule_format, OF B])
  qed
  show ?thesis using BOOL FIRST LAST unfolding DpCoinInnerProgress_def by blast
qed
end
