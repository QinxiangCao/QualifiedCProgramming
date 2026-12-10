theory P005_1891A_sorting_with_twos_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

context includes bit_operations_syntax
begin

definition PowerOfTwoPrefix :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "PowerOfTwoPrefix len n \<longleftrightarrow> (\<exists>m::int. 0 \<le> m \<and> len = zpow 2 m \<and> len \<le> n)"

definition OnePrefixDecrement :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "OnePrefixDecrement before after \<longleftrightarrow> (\<exists>len. PowerOfTwoPrefix len (Zlength before) \<and>
    Zlength after = Zlength before \<and> (\<forall>i. 0 \<le> i \<and> i < Zlength before \<longrightarrow>
      Znth i after 0 = (if i < len then Znth i before 0 - 1 else Znth i before 0)))"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre a \<longleftrightarrow> 1 \<le> Zlength a \<and> Zlength a \<le> 20 \<and> list_all (\<lambda>x. 0 \<le> x \<and> x \<le> 1000) a"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec a out \<longleftrightarrow> (out = 0 \<or> out = 1) \<and>
    (out = 1 \<longleftrightarrow> (\<exists>final. rtranclp OnePrefixDecrement a final \<and> mono_nondec final))"

definition NonPowerOfTwo :: "int \<Rightarrow> bool" where
  "NonPowerOfTwo x \<longleftrightarrow> \<not> (\<exists>m::int. 0 \<le> m \<and> x = zpow 2 m)"

definition SortingWithTwosPrefix :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "SortingWithTwosPrefix a upto \<longleftrightarrow> (\<forall>i. 1 \<le> i \<and> i < upto \<longrightarrow>
    Znth (i-1) a 0 \<le> Znth i a 0 \<or> PowerOfTwoPrefix i (Zlength a))" for a upto

lemma pow_land_pred_zero__power_classification:
  fixes m :: int
  assumes "0 \<le> m"
  shows "qcp_land (zpow 2 m) (zpow 2 m - 1) = 0"
  by (rule bit_eqI) (use assms in \<open>simp add: zpow_def bit_simps flip: mask_eq_exp_minus_1\<close>)

lemma land_pred_power_iff__power_classification:
  fixes x :: int
  assumes "1 \<le> x \<and> x \<le> 20"
  shows "qcp_land x (x-1) = 0 \<longleftrightarrow> (\<exists>m::int. 0 \<le> m \<and> x = zpow 2 m)"
proof
  assume h: "qcp_land x (x-1) = 0"
  have cases: "x=1 \<or> x=2 \<or> x=3 \<or> x=4 \<or> x=5 \<or> x=6 \<or> x=7 \<or> x=8 \<or> x=9 \<or> x=10 \<or>
    x=11 \<or> x=12 \<or> x=13 \<or> x=14 \<or> x=15 \<or> x=16 \<or> x=17 \<or> x=18 \<or> x=19 \<or> x=20"
    using assms by presburger
  have "x=1 \<or> x=2 \<or> x=4 \<or> x=8 \<or> x=16" using cases h by auto
  moreover have "0 \<le> (0::int) \<and> 1 = zpow 2 0" "0 \<le> (1::int) \<and> 2 = zpow 2 1"
    "0 \<le> (2::int) \<and> 4 = zpow 2 2" "0 \<le> (3::int) \<and> 8 = zpow 2 3"
    "0 \<le> (4::int) \<and> 16 = zpow 2 4" by (simp_all add: zpow_def)
  ultimately show "\<exists>m::int. 0 \<le> m \<and> x = zpow 2 m" by blast
next
  assume "\<exists>m::int. 0 \<le> m \<and> x = zpow 2 m"
  then show "qcp_land x (x-1) = 0" using pow_land_pred_zero__power_classification by blast
qed

lemma Zlength_map__final_success:
  fixes f :: "'a \<Rightarrow> 'b" and l :: "'a list"
  shows "Zlength (map f l) = Zlength l"
  by (simp add: Zlength_def)

lemma Znth_map_inbounds__final_success:
  fixes f :: "'a \<Rightarrow> 'b" and l :: "'a list" and i :: int and da :: 'a and db :: 'b
  assumes "0 \<le> i \<and> i < Zlength l"
  shows "Znth i (map f l) db = f (Znth i l da)"
proof -
  have bound: "nat i < length l" using assms by auto
  show ?thesis using bound by (simp add: Znth_def)
qed

lemma one_prefix_decrement_exists__final_success:
  fixes before :: "int list" and len :: int
  assumes "PowerOfTwoPrefix len (Zlength before)"
  shows "\<exists>after. OnePrefixDecrement before after \<and> (\<forall>i. 0 \<le> i \<and> i < Zlength before \<longrightarrow>
    Znth i after 0 = (if i < len then Znth i before 0 - 1 else Znth i before 0))"
proof -
  have bounds: "0 \<le> len" "len \<le> Zlength before"
    using assms by (auto simp: PowerOfTwoPrefix_def zpow_def)
  let ?after = "map (\<lambda>x. x-1) (sublist 0 len before) @ sublist len (Zlength before) before"
  have lp: "Zlength (sublist 0 len before) = len" by (rule Zlength_sublist0[OF bounds])
  have ls: "Zlength (sublist len (Zlength before) before) = Zlength before - len"
    by (rule Zlength_sublist[OF bounds order_refl])
  have lm: "Zlength (map (\<lambda>x. x-1) (sublist 0 len before)) = len"
    by (simp only: Zlength_map__final_success lp)
  have length: "Zlength ?after = Zlength before"
    by (simp only: Zlength_app lm ls; simp)
  have read: "Znth i ?after 0 = (if i < len then Znth i before 0 - 1 else Znth i before 0)"
    if i: "0 \<le> i \<and> i < Zlength before" for i
  proof (cases "i < len")
    case True
    have "Znth i ?after 0 = Znth i (map (\<lambda>x. x-1) (sublist 0 len before)) 0"
      apply (rule app_Znth1)
       using i apply linarith
      using True by (simp only: lm)
    also have "... = Znth i (sublist 0 len before) 0 - 1"
      by (rule Znth_map_inbounds__final_success) (use i True in \<open>simp only: lp; linarith\<close>)
    also have "... = Znth i before 0 - 1" using bounds i True by (simp add: Znth_sublist)
    finally show ?thesis using True by simp
  next
    case False
    have "Znth i ?after 0 = Znth (i-len) (sublist len (Zlength before) before) 0"
      using app_Znth2[where i=i and xs="map (\<lambda>x. x-1) (sublist 0 len before)" and ys="sublist len (Zlength before) before" and d=0]
        bounds i False by (simp only: lm; simp)
    also have "... = Znth i before 0" using bounds i False by (simp add: Znth_sublist)
    finally show ?thesis using False by simp
  qed
  have "OnePrefixDecrement before ?after" unfolding OnePrefixDecrement_def
    by (intro exI[where x=len] conjI assms length allI impI; rule read; assumption)
  then show ?thesis using read by blast
qed

lemma repeat_prefix_decrement__final_success:
  fixes before :: "int list" and len :: int and k :: nat
  assumes "PowerOfTwoPrefix len (Zlength before)"
  shows "\<exists>after. rtranclp OnePrefixDecrement before after \<and> Zlength after = Zlength before \<and>
    (\<forall>i. 0 \<le> i \<and> i < Zlength before \<longrightarrow> Znth i after 0 =
      (if i < len then Znth i before 0 - int k else Znth i before 0))"
  using assms
proof (induction k arbitrary: before)
  case 0
  show ?case by (intro exI[where x=before]) auto
next
  case (Suc k)
  obtain mid where reach: "rtranclp OnePrefixDecrement before mid" and length: "Zlength mid = Zlength before"
    and read: "\<forall>i. 0 \<le> i \<and> i < Zlength before \<longrightarrow> Znth i mid 0 = (if i < len then Znth i before 0-int k else Znth i before 0)"
    using Suc.IH[OF Suc.prems] by blast
  have pow: "PowerOfTwoPrefix len (Zlength mid)" using Suc.prems length by simp
  obtain after where step: "OnePrefixDecrement mid after" and read2: "\<forall>i. 0 \<le> i \<and> i < Zlength mid \<longrightarrow>
    Znth i after 0 = (if i < len then Znth i mid 0-1 else Znth i mid 0)"
    using one_prefix_decrement_exists__final_success[OF pow] by blast
  have r: "rtranclp OnePrefixDecrement before after" by (rule rtranclp.rtrancl_into_rtrancl[OF reach step])
  have step_length: "Zlength after = Zlength mid"
    apply (insert step)
    unfolding OnePrefixDecrement_def
    apply (erule exE)
    apply (erule conjE)
    apply (erule conjE)
    by assumption
  have l: "Zlength after = Zlength before" using step_length length by simp
  have read3: "\<forall>i. 0 \<le> i \<and> i < Zlength before \<longrightarrow> Znth i after 0 =
    (if i < len then Znth i before 0-int (Suc k) else Znth i before 0)"
  proof (intro allI impI)
    fix i assume hi: "0 \<le> i \<and> i < Zlength before"
    have hi2: "0 \<le> i \<and> i < Zlength mid" using hi length by simp
    note r1 = read[rule_format, OF hi]
    note r2 = read2[rule_format, OF hi2]
    show "Znth i after 0 = (if i < len then Znth i before 0-int (Suc k) else Znth i before 0)"
      using r1 r2 by (cases "i < len") auto
  qed
  show ?case by (intro exI[where x=after] conjI r l read3)
qed

lemma sorting_prefix_reachable_upto__final_success:
  fixes n :: nat and a :: "int list"
  assumes "int (Suc n) \<le> Zlength a" "SortingWithTwosPrefix a (int (Suc n))"
  shows "\<exists>final. rtranclp OnePrefixDecrement a final \<and> Zlength final = Zlength a \<and>
    (\<forall>j. 1 \<le> j \<and> j < int (Suc n) \<longrightarrow> Znth (j-1) final 0 \<le> Znth j final 0) \<and>
    (\<forall>j. int (Suc n)-1 \<le> j \<and> j < Zlength a \<longrightarrow> Znth j final 0 = Znth j a 0)"
  using assms
proof (induction n arbitrary: a)
  case 0
  show ?case by (intro exI[where x=a]) auto
next
  case (Suc n)
  let ?b = "int (Suc n)"
  have prevlen: "?b \<le> Zlength a" using Suc.prems(1) by simp
  have prevsort: "SortingWithTwosPrefix a ?b" using Suc.prems(2)
    unfolding SortingWithTwosPrefix_def by auto
  obtain mid where reach: "rtranclp OnePrefixDecrement a mid" and length: "Zlength mid = Zlength a"
    and sorted: "\<forall>j. 1 \<le> j \<and> j < ?b \<longrightarrow> Znth (j-1) mid 0 \<le> Znth j mid 0"
    and tail: "\<forall>j. ?b-1 \<le> j \<and> j < Zlength a \<longrightarrow> Znth j mid 0 = Znth j a 0"
    using Suc.IH[OF prevlen prevsort] by blast
  show ?case
  proof (cases "Znth (?b-1) mid 0 \<le> Znth ?b mid 0")
    case True
    have ord: "\<forall>j. 1 \<le> j \<and> j < int (Suc (Suc n)) \<longrightarrow> Znth (j-1) mid 0 \<le> Znth j mid 0"
    proof (intro allI impI)
      fix j assume j: "1 \<le> j \<and> j < int (Suc (Suc n))"
      have "j < ?b \<or> j = ?b" using j by presburger
      then show "Znth (j-1) mid 0 \<le> Znth j mid 0" using sorted True j by auto
    qed
    show ?thesis using reach length ord tail by (intro exI[where x=mid]) auto
  next
    case False
    have bb: "1 \<le> ?b" "?b < Zlength a" using Suc.prems(1) by simp_all
    have choice: "Znth (?b-1) a 0 \<le> Znth ?b a 0 \<or> PowerOfTwoPrefix ?b (Zlength a)"
    proof -
      have bd: "1 \<le> ?b \<and> ?b < int (Suc (Suc n))" by simp
      have all: "\<forall>i. 1 \<le> i \<and> i < int (Suc (Suc n)) \<longrightarrow>
        Znth (i-1) a 0 \<le> Znth i a 0 \<or> PowerOfTwoPrefix i (Zlength a)"
        using Suc.prems(2) unfolding SortingWithTwosPrefix_def .
      show ?thesis by (rule all[rule_format, OF bd])
    qed
    have eq1: "Znth (?b-1) mid 0 = Znth (?b-1) a 0" using tail bb by auto
    have eq2: "Znth ?b mid 0 = Znth ?b a 0" using tail bb by auto
    have pow: "PowerOfTwoPrefix ?b (Zlength mid)" using choice False eq1 eq2 length by auto
    let ?gap = "Znth (?b-1) mid 0 - Znth ?b mid 0"
    have gap: "0 < ?gap" using False by simp
    obtain final where steps: "rtranclp OnePrefixDecrement mid final" and fl: "Zlength final = Zlength mid"
      and reads: "\<forall>i. 0 \<le> i \<and> i < Zlength mid \<longrightarrow> Znth i final 0 =
        (if i < ?b then Znth i mid 0 - int (nat ?gap) else Znth i mid 0)"
      using repeat_prefix_decrement__final_success[OF pow, where k="nat ?gap"] by blast
    have ord: "Znth (j-1) final 0 \<le> Znth j final 0"
      if j: "1 \<le> j \<and> j < int (Suc (Suc n))" for j
    proof -
      have ji: "0 \<le> j-1 \<and> j-1 < Zlength mid" "0 \<le> j \<and> j < Zlength mid"
        using j bb length by auto
      have rd1: "Znth (j-1) final 0 = (if j-1 < ?b then Znth (j-1) mid 0 - ?gap else Znth (j-1) mid 0)"
        using reads[rule_format, OF ji(1)] gap by simp
      have rd2: "Znth j final 0 = (if j < ?b then Znth j mid 0 - ?gap else Znth j mid 0)"
        using reads[rule_format, OF ji(2)] gap by simp
      have "j < ?b \<or> j = ?b" using j by presburger
      then show ?thesis using rd1 rd2 sorted j by auto
    qed
    have ft: "Znth j final 0 = Znth j a 0"
      if j: "int (Suc (Suc n))-1 \<le> j \<and> j < Zlength a" for j
    proof -
      have ji: "0 \<le> j \<and> j < Zlength mid" using j length by auto
      have "Znth j final 0 = Znth j mid 0" using reads[rule_format, OF ji] j by simp
      then show ?thesis using tail j by auto
    qed
    have r: "rtranclp OnePrefixDecrement a final" by (rule rtranclp_trans[OF reach steps])
    have final_length: "Zlength final = Zlength a" using fl length by simp
    show ?thesis
      apply (rule exI[where x=final])
      apply (intro conjI)
         apply (rule r)
        apply (rule final_length)
       apply (intro allI impI; rule ord; assumption)
      by (intro allI impI; rule ft; assumption)
  qed
qed

lemma sorting_prefix_reachable_monotone__final_success:
  fixes a :: "int list"
  assumes "1 \<le> Zlength a" "SortingWithTwosPrefix a (Zlength a)"
  shows "\<exists>final. rtranclp OnePrefixDecrement a final \<and> mono_nondec final"
proof -
  obtain x xs where shape: "a = x#xs" using assms(1) by (cases a) auto
  have len: "int (Suc (length xs)) = Zlength a" using shape by simp
  obtain final where r: "rtranclp OnePrefixDecrement a final" and l: "Zlength final = Zlength a"
    and s: "\<forall>j. 1 \<le> j \<and> j < int (Suc (length xs)) \<longrightarrow> Znth (j-1) final 0 \<le> Znth j final 0"
    using sorting_prefix_reachable_upto__final_success[where n="length xs" and a=a] assms(2) len by auto
  have mono: "mono_nondec final" unfolding mono_nondec_iff_adjacent
  proof (intro allI impI)
    fix i assume "0 \<le> i" "i+1 < Zlength final"
    then have "1 \<le> i+1 \<and> i+1 < int (Suc (length xs))" using l len by simp
    then show "Znth i final 0 \<le> Znth (i+1) final 0" using s[rule_format, of "i+1"] by simp
  qed
  show ?thesis by (intro exI[where x=final] conjI r mono)
qed

lemma one_prefix_decrement_preserves_nonpower_descent__final_failure:
  fixes before after :: "int list" and i :: int
  assumes "OnePrefixDecrement before after" "NonPowerOfTwo i" "1 \<le> i \<and> i < Zlength before"
    "Znth (i-1) before 0 > Znth i before 0"
  shows "Zlength after = Zlength before \<and> Znth (i-1) after 0 > Znth i after 0"
proof -
  obtain len m where pow: "0 \<le> m" "len = zpow 2 m" and l: "Zlength after = Zlength before"
    and r: "\<forall>j. 0 \<le> j \<and> j < Zlength before \<longrightarrow>
      Znth j after 0 = (if j < len then Znth j before 0-1 else Znth j before 0)"
    using assms(1) unfolding OnePrefixDecrement_def PowerOfTwoPrefix_def by blast
  have ne: "i \<noteq> len" using assms(2) pow unfolding NonPowerOfTwo_def by blast
  have il: "0 \<le> i-1 \<and> i-1 < Zlength before" and ir: "0 \<le> i \<and> i < Zlength before" using assms(3) by auto
  note rd1 = r[rule_format, OF il]
  note rd2 = r[rule_format, OF ir]
  have "Znth (i-1) after 0 > Znth i after 0"
    using rd1 rd2 ne assms(4) by (cases "i < len") auto
  then show ?thesis using l by simp
qed

lemma reachable_preserves_nonpower_descent__final_failure:
  fixes before after :: "int list" and i :: int
  assumes "rtranclp OnePrefixDecrement before after" "NonPowerOfTwo i" "1 \<le> i \<and> i < Zlength before"
    "Znth (i-1) before 0 > Znth i before 0"
  shows "Zlength after = Zlength before \<and> Znth (i-1) after 0 > Znth i after 0"
  using assms(1)
proof (induction rule: rtranclp_induct)
  case base
  show ?case using assms(4) by simp
next
  case (step mid after)
  have bounds: "1 \<le> i \<and> i < Zlength mid" using step.IH assms(3) by simp
  have r: "Zlength after = Zlength mid \<and> Znth (i-1) after 0 > Znth i after 0"
    by (rule one_prefix_decrement_preserves_nonpower_descent__final_failure[OF step.hyps(2) assms(2) bounds]) (use step.IH in simp)
  show ?case using r step.IH by simp
qed

lemma reachable_nonpower_descent_refutes_mono__final_failure:
  fixes before :: "int list" and i :: int
  assumes "NonPowerOfTwo i" "1 \<le> i \<and> i < Zlength before" "Znth (i-1) before 0 > Znth i before 0"
  shows "\<not> (\<exists>after. rtranclp OnePrefixDecrement before after \<and> mono_nondec after)"
proof
  assume "\<exists>after. rtranclp OnePrefixDecrement before after \<and> mono_nondec after"
  then obtain after where r: "rtranclp OnePrefixDecrement before after" and m: "mono_nondec after" by blast
  have bad: "Zlength after = Zlength before \<and> Znth (i-1) after 0 > Znth i after 0"
    by (rule reachable_preserves_nonpower_descent__final_failure[OF r assms])
  have bounds: "0 \<le> i-1" "i-1 \<le> i" "i < Zlength after" using bad assms(2) by auto
  have mall: "\<forall>j k. 0 \<le> j \<longrightarrow> j \<le> k \<longrightarrow> k < Zlength after \<longrightarrow> Znth j after 0 \<le> Znth k after 0"
    using m unfolding mono_nondec_def .
  have "Znth (i-1) after 0 \<le> Znth i after 0"
    by (rule mall[rule_format, OF bounds])
  then show False using bad by simp
qed

end

end
