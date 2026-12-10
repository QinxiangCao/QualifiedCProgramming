theory P012_1326A_bad_ugly_numbers_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition DecimalValue :: "int list \<Rightarrow> int" where
  "DecimalValue digits = foldl (\<lambda>value digit. 10 * value + digit) 0 digits"

definition BadUglyDigits :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "BadUglyDigits n digits \<longleftrightarrow>
    Zlength digits = n \<and> list_all (\<lambda>d. 1 \<le> d \<and> d \<le> 9) digits \<and>
    DecimalValue digits > 0 \<and> list_all (\<lambda>d. \<not> d dvd DecimalValue digits) digits"

definition Pre :: "int \<Rightarrow> bool" where
  "Pre n \<longleftrightarrow> 1 \<le> n \<and> n \<le> 100000"

definition Spec :: "int \<Rightarrow> int list option \<Rightarrow> bool" where
  "Spec n out \<longleftrightarrow>
    (\<exists>digits. out = Some digits \<and> BadUglyDigits n digits) \<or>
    (out = None \<and> (\<forall>digits. \<not> BadUglyDigits n digits))"

lemma decimal_value_acc_last_digit_mod_2__spec_results:
  fixes digits :: "int list" and acc :: int
  assumes "digits \<noteq> []"
  shows "foldl (\<lambda>value digit. 10 * value + digit) acc digits mod 2 =
    (if digits = [] then 0 else last digits) mod 2"
  using assms
proof (induction digits arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  note step = Cons.IH
  show ?case
  proof (cases ds)
    case Nil
    have "(10 * acc + d) mod 2 = d mod 2"
      by presburger
    then show ?thesis using Nil by simp
  next
    case (Cons e es)
    have h: "foldl (\<lambda>value digit. 10 * value + digit) (10 * acc + d) ds mod 2 =
        (if ds = [] then 0 else last ds) mod 2"
      using step[where acc="10 * acc + d"] Cons by blast
    show ?thesis using h Cons by simp
  qed
qed

lemma decimal_value_last_digit_mod_2__spec_results:
  fixes digits :: "int list"
  assumes "digits \<noteq> []"
  shows "DecimalValue digits mod 2 = (if digits = [] then 0 else last digits) mod 2"
  unfolding DecimalValue_def
  by (rule decimal_value_acc_last_digit_mod_2__spec_results[OF assms])

lemma decimal_value_acc_digit_sum_mod_3__spec_results:
  fixes digits :: "int list" and acc :: int
  shows "foldl (\<lambda>value digit. 10 * value + digit) acc digits mod 3 =
    (acc + foldr (+) digits 0) mod 3"
proof (induction digits arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have eq: "10 * acc + d + foldr (+) ds 0 =
      (acc + (d + foldr (+) ds 0)) + (3 * acc) * 3"
    by (simp add: algebra_simps)
  have md: "(10 * acc + d + foldr (+) ds 0) mod 3 =
      (acc + (d + foldr (+) ds 0)) mod 3"
    by (subst eq, rule mod_mult_self1)
  show ?case using Cons.IH[where acc="10 * acc + d"] md
    by (simp only: foldl_Cons foldr_Cons comp_apply)
qed

lemma decimal_value_digit_sum_mod_3__spec_results:
  fixes digits :: "int list"
  shows "DecimalValue digits mod 3 = foldr (+) digits 0 mod 3"
  unfolding DecimalValue_def
  using decimal_value_acc_digit_sum_mod_3__spec_results[where digits=digits and acc=0] by simp

lemma all_Znth_eq_Forall__spec_results:
  fixes l :: "int list" and d v :: int
  assumes "\<forall>k. 0 \<le> k \<and> k < Zlength l \<longrightarrow> Znth k l d = v"
  shows "list_all (\<lambda>x. x = v) l"
proof -
  have "\<forall>j < length l. l ! j = v"
  proof (intro allI impI)
    fix j assume "j < length l"
    then show "l ! j = v" using assms[rule_format, of "int j"]
      by (simp add: Zlength_def Znth_def)
  qed
  then show ?thesis by (auto simp: list_all_iff in_set_conv_nth)
qed

lemma fold_right_add_of_Forall_eq__spec_results:
  fixes l :: "int list" and v :: int
  assumes "list_all (\<lambda>x. x = v) l"
  shows "foldr (+) l 0 = v * Zlength l"
  using assms by (induction l) (auto simp: Zlength_def algebra_simps)

lemma decimal_fold_positive__spec_results:
  fixes digits :: "int list" and acc :: int
  assumes "0 < acc" "list_all (\<lambda>d. 0 \<le> d) digits"
  shows "0 < foldl (\<lambda>value digit. 10 * value + digit) acc digits"
  using assms
proof (induction digits arbitrary: acc)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have hd: "0 \<le> d" using Cons.prems(2) by simp
  have "0 < 10 * acc + d" using Cons.prems(1) hd by linarith
  then show ?case using Cons.IH Cons.prems by simp
qed

lemma last_of_Forall_eq__spec_results:
  fixes l :: "int list" and v d :: int
  assumes "l \<noteq> []" "list_all (\<lambda>x. x = v) l"
  shows "(if l = [] then d else last l) = v"
  using assms last_in_set[of l] by (auto simp: list_all_iff)

lemma last_cons_nonempty__spec_results:
  fixes a d :: int and l :: "int list"
  assumes "l \<noteq> []"
  shows "(if a # l = [] then d else last (a # l)) =
    (if l = [] then d else last l)"
  using assms by simp

lemma two_then_threes_bad_ugly__spec_results:
  fixes n :: int and digits :: "int list"
  assumes "2 \<le> n" "Zlength digits = n" "Znth 0 digits 0 = 2"
    "\<forall>k. 1 \<le> k \<and> k < n \<longrightarrow> Znth k digits 0 = 3"
  shows "BadUglyDigits n digits"
proof -
  obtain d ds where shape: "digits = d # ds"
    using assms(1,2) by (cases digits) (auto simp: Zlength_def)
  have d: "d = 2" using assms(3) shape by (simp add: Znth_def)
  have len: "Zlength ds = n - 1" using assms(2) shape
    by (simp add: Zlength_def; linarith)
  have dsvals: "list_all (\<lambda>x. x = 3) ds"
  proof (rule all_Znth_eq_Forall__spec_results[where d=0])
    show "\<forall>k. 0 \<le> k \<and> k < Zlength ds \<longrightarrow> Znth k ds 0 = 3"
    proof (intro allI impI)
      fix k assume hk: "0 \<le> k \<and> k < Zlength ds"
      have "1 \<le> k + 1 \<and> k + 1 < n" using hk len by linarith
      then have entry: "Znth (k + 1) digits 0 = 3" using assms(4) by blast
      have kp: "0 < k + 1" using hk by linarith
      have shift: "Znth (k + 1) (d # ds) 0 = Znth k ds 0"
        using Znth_cons[OF kp, where a=d and xs=ds and d=0] by simp
      show "Znth k ds 0 = 3" using entry shape shift by simp
    qed
  qed
  have ne: "ds \<noteq> []" using len assms(1) by (auto simp: Zlength_def)
  have nonneg: "list_all (\<lambda>x. 0 \<le> x) ds"
    using dsvals by (auto simp: list_all_iff)
  have two_pos: "(0::int) < 2" by simp
  have fp: "0 < foldl (\<lambda>value digit. 10 * value + digit) 2 ds"
    by (rule decimal_fold_positive__spec_results[OF two_pos nonneg])
  have pos: "0 < DecimalValue digits"
    using fp by (simp add: DecimalValue_def shape d)
  have mod2: "DecimalValue digits mod 2 = 1"
    using decimal_value_last_digit_mod_2__spec_results[where digits=digits]
      last_of_Forall_eq__spec_results[where d=0, OF ne dsvals]
    by (simp add: shape d ne)
  have mod3: "DecimalValue digits mod 3 = 2"
    using decimal_value_digit_sum_mod_3__spec_results[where digits=digits]
      fold_right_add_of_Forall_eq__spec_results[OF dsvals]
    by (simp add: shape d)
  have nodiv: "\<not> 2 dvd DecimalValue digits \<and> \<not> 3 dvd DecimalValue digits"
    using mod2 mod3 by auto
  show ?thesis using assms(2) dsvals pos nodiv
    by (auto simp: BadUglyDigits_def shape d list_all_iff)
qed

lemma no_bad_ugly_length_one__spec_results:
  fixes digits :: "int list"
  shows "\<not> BadUglyDigits 1 digits"
proof
  assume bad: "BadUglyDigits 1 digits"
  then have "length digits = 1" by (simp add: BadUglyDigits_def Zlength_def)
  then obtain d where "digits = [d]" by (cases digits) auto
  then show False using bad by (simp add: BadUglyDigits_def DecimalValue_def)
qed

lemma Znth_map_inbounds_Z__spec_results:
  fixes f :: "int \<Rightarrow> int" and l :: "int list" and i da db :: int
  assumes "0 \<le> i \<and> i < Zlength l"
  shows "Znth i (map f l) db = f (Znth i l da)"
proof -
  have nonneg: "0 \<le> i" using assms by blast
  have upper: "i < int (length l)" using assms by simp
  have bound: "nat i < length l" using nonneg upper by simp
  show ?thesis using bound by (simp add: Znth_def)
qed

lemma Zlength_map_Z__spec_results:
  fixes f :: "int \<Rightarrow> int" and l :: "int list"
  shows "Zlength (map f l) = Zlength l"
  by (simp add: Zlength_def)

end
