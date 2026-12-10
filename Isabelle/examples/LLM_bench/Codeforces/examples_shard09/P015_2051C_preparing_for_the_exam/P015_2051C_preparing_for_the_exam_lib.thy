theory P015_2051C_preparing_for_the_exam_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition Pre :: "int \<Rightarrow> int list \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> bool" where
  "Pre n missing known \<longleftrightarrow> distinct missing \<and> mono_inc missing \<and> (\<exists>q. known q)"

definition CanPass :: "int \<Rightarrow> int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> bool" where
  "CanPass n missing_question known \<longleftrightarrow> (\<forall>q. 1 \<le> q \<and> q \<le> n \<longrightarrow> q = missing_question \<or> known q)"

definition QuestionResult :: "int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "QuestionResult n known missing_question result \<longleftrightarrow>
    (result = 1 \<and> CanPass n missing_question known) \<or>
    (result = 0 \<and> \<not> CanPass n missing_question known)"

definition Spec :: "int \<Rightarrow> int list \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec n missing known out \<longleftrightarrow> list_all2 (QuestionResult n known) missing out"

definition KnownFlagsBridge :: "int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int list \<Rightarrow> bool" where
  "KnownFlagsBridge n known flags \<longleftrightarrow> Zlength flags = n + 1 \<and>
    (\<forall>q. 1 \<le> q \<and> q \<le> n \<longrightarrow>
      ((known q \<and> Znth q flags 0 \<noteq> 0) \<or> (\<not> known q \<and> Znth q flags 0 = 0)))"

definition ResultDigitByte :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "ResultDigitByte result byte \<longleftrightarrow> (result = 0 \<and> byte = 48) \<or> (result = 1 \<and> byte = 49)"

definition ResultStringBridge :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "ResultStringBridge out bytes \<longleftrightarrow> Zlength bytes = Zlength out + 1 \<and>
    list_all2 ResultDigitByte out (sublist 0 (Zlength out) bytes) \<and> Znth (Zlength out) bytes 0 = 0"

definition UnknownPrefixSummary :: "int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "UnknownPrefixSummary n known next unknown only \<longleftrightarrow> 1 \<le> next \<and> next \<le> n + 1 \<and>
    ((unknown = 0 \<and> (\<forall>q. 1 \<le> q \<and> q < next \<longrightarrow> known q)) \<or>
     (unknown = 1 \<and> 1 \<le> only \<and> only < next \<and> \<not> known only \<and>
       (\<forall>q. 1 \<le> q \<and> q < next \<longrightarrow> q = only \<or> known q)) \<or>
     (2 \<le> unknown \<and> (\<exists>q1 q2. 1 \<le> q1 \<and> q1 < next \<and> 1 \<le> q2 \<and> q2 < next \<and>
       q1 \<noteq> q2 \<and> \<not> known q1 \<and> \<not> known q2)))"

definition ResultPrefix :: "int \<Rightarrow> int list \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "ResultPrefix n missing known upto out bytes \<longleftrightarrow>
    Zlength out = upto \<and> Zlength bytes = upto \<and>
    Spec n (sublist 0 upto missing) known out \<and> list_all2 ResultDigitByte out bytes"
  for upto

lemma unknown_prefix_summary_unknown_step__prefix_scan:
  fixes n q unknown only :: int and known :: "int \<Rightarrow> bool"
  assumes "1 \<le> q \<and> q \<le> n" "UnknownPrefixSummary n known q unknown only" "\<not> known q"
  shows "UnknownPrefixSummary n known (q + 1) (unknown + 1) q"
proof -
  have b: "1 \<le> q+1 \<and> q+1 \<le> n+1" using assms(1) by linarith
  from assms(2) have cases0:
    "(unknown = 0 \<and> (\<forall>x. 1 \<le> x \<and> x < q \<longrightarrow> known x)) \<or>
     (unknown = 1 \<and> 1 \<le> only \<and> only < q \<and> \<not> known only \<and>
       (\<forall>x. 1 \<le> x \<and> x < q \<longrightarrow> x = only \<or> known x)) \<or>
     (2 \<le> unknown \<and> (\<exists>x y. 1 \<le> x \<and> x < q \<and> 1 \<le> y \<and> y < q \<and>
       x \<noteq> y \<and> \<not> known x \<and> \<not> known y))"
    unfolding UnknownPrefixSummary_def by blast
  consider (zero) "unknown = 0 \<and> (\<forall>x. 1 \<le> x \<and> x < q \<longrightarrow> known x)"
    | (one) "unknown = 1 \<and> 1 \<le> only \<and> only < q \<and> \<not> known only \<and>
       (\<forall>x. 1 \<le> x \<and> x < q \<longrightarrow> x = only \<or> known x)"
    | (many) "2 \<le> unknown \<and> (\<exists>x y. 1 \<le> x \<and> x < q \<and> 1 \<le> y \<and> y < q \<and>
       x \<noteq> y \<and> \<not> known x \<and> \<not> known y)"
    using cases0 by blast
  then show ?thesis
  proof cases
    case zero
    have all0: "\<forall>x. 1 \<le> x \<and> x < q+1 \<longrightarrow> x=q \<or> known x"
    proof (intro allI impI)
      fix x :: int
      assume hx: "1 \<le> x \<and> x < q+1"
      show "x=q \<or> known x"
      proof (cases "x=q")
        case True then show ?thesis by simp
      next
        case False
        have "1 \<le> x \<and> x < q" using hx False by linarith
        with zero show ?thesis by blast
      qed
    qed
    show ?thesis using b zero assms(1,3) all0 unfolding UnknownPrefixSummary_def by auto
  next
    case one
      have witness: "\<exists>x y. 1 \<le> x \<and> x < q+1 \<and> 1 \<le> y \<and> y < q+1 \<and>
        x \<noteq> y \<and> \<not> known x \<and> \<not> known y"
        apply (rule exI[where x=only])
        apply (rule exI[where x=q])
        using one assms(1,3) by auto
      show ?thesis using b one witness unfolding UnknownPrefixSummary_def by auto
  next
    case many
      then obtain x y where xy: "1 \<le> x" "x < q" "1 \<le> y" "y < q" "x \<noteq> y" "\<not> known x" "\<not> known y" by blast
      have witness: "\<exists>x y. 1 \<le> x \<and> x < q+1 \<and> 1 \<le> y \<and> y < q+1 \<and>
        x \<noteq> y \<and> \<not> known x \<and> \<not> known y"
        apply (rule exI[where x=x])
        apply (rule exI[where x=y])
        using xy by auto
      show ?thesis using b many witness unfolding UnknownPrefixSummary_def by auto
  qed
qed

lemma unknown_prefix_summary_known_step__prefix_scan:
  fixes n q unknown only :: int and known :: "int \<Rightarrow> bool"
  assumes "1 \<le> q \<and> q \<le> n" "UnknownPrefixSummary n known q unknown only" "known q"
  shows "UnknownPrefixSummary n known (q + 1) unknown only"
proof -
  have bounds: "1 \<le> q+1 \<and> q+1 \<le> n+1" using assms(1) by linarith
  have interval: "\<And>x::int. (1 \<le> x \<and> x < q+1) \<longleftrightarrow> ((1 \<le> x \<and> x < q) \<or> x=q)"
    using assms(1) by linarith
  have grow: "\<And>P::int \<Rightarrow> bool. P q \<Longrightarrow> (\<forall>x. 1 \<le> x \<and> x < q \<longrightarrow> P x) \<Longrightarrow>
    (\<forall>x. 1 \<le> x \<and> x < q+1 \<longrightarrow> P x)"
    by (simp only: interval; blast)
  consider (zero) "unknown = 0" "\<forall>x. 1 \<le> x \<and> x < q \<longrightarrow> known x"
    | (one) "unknown = 1" "1 \<le> only" "only < q" "\<not> known only"
       "\<forall>x. 1 \<le> x \<and> x < q \<longrightarrow> x = only \<or> known x"
    | (many) x y where "2 \<le> unknown" "1 \<le> x" "x < q" "1 \<le> y" "y < q"
       "x \<noteq> y" "\<not> known x" "\<not> known y"
    using assms(2) unfolding UnknownPrefixSummary_def by blast
  then show ?thesis
  proof cases
    case zero
    have all0: "\<forall>x. 1 \<le> x \<and> x < q+1 \<longrightarrow> known x" by (rule grow[OF assms(3) zero(2)])
    show ?thesis using bounds zero(1) all0 unfolding UnknownPrefixSummary_def by blast
  next
    case one
    have all1: "\<forall>x. 1 \<le> x \<and> x < q+1 \<longrightarrow> x=only \<or> known x"
      by (rule grow[OF _ one(5)]; simp add: assms(3))
    show ?thesis using bounds one(1-4) all1 unfolding UnknownPrefixSummary_def by auto
  next
    case (many x y)
    have witness: "\<exists>x y. 1 \<le> x \<and> x < q+1 \<and> 1 \<le> y \<and> y < q+1 \<and>
      x \<noteq> y \<and> \<not> known x \<and> \<not> known y"
      apply (rule exI[where x=x])
      apply (rule exI[where x=y])
      using many by auto
    show ?thesis using bounds many(1) witness unfolding UnknownPrefixSummary_def by blast
  qed
qed

lemma result_prefix_extend__result_steps:
  assumes "0 \<le> i \<and> i < Zlength missing"
    "ResultPrefix n missing known i out bytes"
    "QuestionResult n known (Znth i missing 0) result" "ResultDigitByte result byte"
  shows "ResultPrefix n missing known (i + 1) (out @ [result]) (bytes @ [byte])"
proof -
  have slice: "sublist 0 (i+1) missing = sublist 0 i missing @ [Znth i missing 0]"
    using Length.sublist_split[of 0 i "i+1" missing] Length.sublist_single[of i missing 0] assms(1)
    by auto
  show ?thesis using assms unfolding ResultPrefix_def Spec_def
    by (simp add: slice list_all2_appendI)
qed

lemma result_prefix_accept_only__result_steps:
  assumes "0 \<le> i \<and> i < Zlength missing" "unknown = 1" "Znth i missing 0 = only"
    "UnknownPrefixSummary n known (n+1) unknown only" "ResultPrefix n missing known i out bytes"
  shows "ResultPrefix n missing known (i+1) (out @ [1]) (bytes @ [49])"
proof (rule result_prefix_extend__result_steps[OF assms(1,5)])
  show "QuestionResult n known (Znth i missing 0) 1"
    using assms(2-4) unfolding UnknownPrefixSummary_def QuestionResult_def CanPass_def
    by (auto; presburger)
  show "ResultDigitByte 1 49" by (simp add: ResultDigitByte_def)
qed

lemma result_prefix_accept_all_known__result_steps:
  assumes "0 \<le> i \<and> i < Zlength missing" "unknown = 0"
    "UnknownPrefixSummary n known (n+1) unknown only" "ResultPrefix n missing known i out bytes"
  shows "ResultPrefix n missing known (i+1) (out @ [1]) (bytes @ [49])"
proof (rule result_prefix_extend__result_steps[OF assms(1,4)])
  show "QuestionResult n known (Znth i missing 0) 1"
    using assms(2,3) unfolding UnknownPrefixSummary_def QuestionResult_def CanPass_def
    by (auto; presburger)
  show "ResultDigitByte 1 49" by (simp add: ResultDigitByte_def)
qed

lemma result_prefix_reject_many_unknown__result_steps:
  assumes "0 \<le> i \<and> i < Zlength missing" "2 \<le> unknown"
    "UnknownPrefixSummary n known (n+1) unknown only" "ResultPrefix n missing known i out bytes"
  shows "ResultPrefix n missing known (i+1) (out @ [0]) (bytes @ [48])"
proof (rule result_prefix_extend__result_steps[OF assms(1,4)])
  show "QuestionResult n known (Znth i missing 0) 0"
    using assms(2,3) unfolding UnknownPrefixSummary_def QuestionResult_def CanPass_def
    by (auto; presburger)
  show "ResultDigitByte 0 48" by (simp add: ResultDigitByte_def)
qed

lemma result_prefix_reject_other__result_steps:
  assumes "0 \<le> i \<and> i < Zlength missing" "unknown = 1" "Znth i missing 0 \<noteq> only"
    "UnknownPrefixSummary n known (n+1) unknown only" "ResultPrefix n missing known i out bytes"
  shows "ResultPrefix n missing known (i+1) (out @ [0]) (bytes @ [48])"
proof (rule result_prefix_extend__result_steps[OF assms(1,5)])
  show "QuestionResult n known (Znth i missing 0) 0"
    using assms(2-4) unfolding UnknownPrefixSummary_def QuestionResult_def CanPass_def
    by (auto; presburger)
  show "ResultDigitByte 0 48" by (simp add: ResultDigitByte_def)
qed

lemma result_prefix_finish__final_result:
  fixes upto :: int
  assumes "upto = Zlength missing" "ResultPrefix n missing known upto out bytes"
  shows "Spec n missing known out \<and> ResultStringBridge out (bytes @ [0])"
proof -
  have lens: "Zlength out = Zlength bytes" using assms unfolding ResultPrefix_def by auto
  have slice: "sublist 0 upto missing = missing" by (rule Length.sublist_self[OF assms(1)])
  have sp: "Spec n missing known out" using assms(2) unfolding ResultPrefix_def slice by blast
  have prefix: "sublist 0 (Zlength out) (bytes @ [0]) = bytes"
    by (subst lens; rule Length.sublist_app_exact1)
  have zero: "Znth (Zlength bytes) (bytes @ [0]) (0::int) = 0"
    by (subst Length.app_Znth2; simp add: Znth_def)
  have bridge: "ResultStringBridge out (bytes @ [0])"
  proof (unfold ResultStringBridge_def, intro conjI)
    show "Zlength (bytes @ [0]) = Zlength out + 1" using lens by simp
    have digits: "list_all2 ResultDigitByte out bytes" using assms(2) unfolding ResultPrefix_def by blast
    show "list_all2 ResultDigitByte out (sublist 0 (Zlength out) (bytes @ [0]))"
      unfolding prefix by (fact digits)
    show "Znth (Zlength out) (bytes @ [0]) 0 = 0" unfolding lens by (fact zero)
  qed
  show ?thesis using sp bridge by blast
qed

end
