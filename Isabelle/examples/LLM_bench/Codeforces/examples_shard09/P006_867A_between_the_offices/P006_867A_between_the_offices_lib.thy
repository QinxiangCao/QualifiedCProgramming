theory P006_867A_between_the_offices_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition TransitionCount :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "TransitionCount days from to =
    sum_range 0 (Zlength days - 2)
      (\<lambda>i. if Znth i days 0 = from \<and> Znth (i+1) days 0 = to then 1 else 0)"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre days = True"

definition Spec :: "int list \<Rightarrow> bool \<Rightarrow> bool" where
  "Spec days out =
    ((out = True \<and> TransitionCount days 83 70 > TransitionCount days 70 83) \<or>
     (out = False \<and> TransitionCount days 83 70 \<le> TransitionCount days 70 83))"

definition VerdictCode :: "bool \<Rightarrow> int \<Rightarrow> bool" where
  "VerdictCode answer code =
    ((answer = True \<and> code = 1) \<or> (answer = False \<and> code = 0))"

lemma transition_pair_balance__endpoint_verdicts:
  fixes x y :: int
  assumes "x = 83 \<or> x = 70" "y = 83 \<or> y = 70"
  shows "(if x = 83 \<and> y = 70 then (1::int) else 0) -
    (if x = 70 \<and> y = 83 then 1 else 0) =
    (if x = 83 then 1 else 0) - (if y = 83 then 1 else 0)"
  using assms by auto

context
  includes sumlib_range_syntax
begin

lemma endpoint_indicator_telescope__endpoint_verdicts:
  fixes f :: "int \<Rightarrow> int" and high :: int
  assumes "1 \<le> high"
  shows "(ZSUM i = 0 ..< high. f i - f (i+1)) = f 0 - f high"
proof -
  have L: "0 < high" and R: "1 \<le> high" using assms by linarith+
  have S: "(ZSUM i = 0 ..< high. f (i+1)) = (ZSUM i = 1 ..< high+1. f i)"
    using sum_Z_range_shift_1[where low=0 and high=high and f=f] by simp
  have C: "(ZSUM i = 0 ..< high. f i) = f 0 + (ZSUM i = 1 ..< high. f i)"
    using sum_Z_range_cons[OF L, where f=f] by simp
  have T: "(ZSUM i = 1 ..< high+1. f i) = (ZSUM i = 1 ..< high. f i) + f high"
    by (rule sum_Z_range_extend_right[OF R])
  have D: "(ZSUM i = 0 ..< high. f i - f (i+1)) =
      (ZSUM i = 0 ..< high. f i) - (ZSUM i = 0 ..< high. f (i+1))"
    by (rule sum_Z_range_sub)
  show ?thesis using D S C T by linarith
qed

lemma transition_count_balance_by_endpoints__endpoint_verdicts:
  fixes days :: "int list"
  assumes L: "2 \<le> Zlength days"
    and A: "\<forall>i. 0 \<le> i \<and> i < Zlength days \<longrightarrow>
      Znth i days 0 = 83 \<or> Znth i days 0 = 70"
  shows "TransitionCount days 83 70 - TransitionCount days 70 83 =
    (if Znth 0 days 0 = 83 then 1 else 0) -
    (if Znth (Zlength days - 1) days 0 = 83 then 1 else 0)"
proof -
  have E: "Zlength days - 2 + 1 = Zlength days - 1" by simp
  have B: "1 \<le> Zlength days - 1" using L by linarith
  have P: "\<And>i. 0 \<le> i \<and> i < Zlength days - 1 \<Longrightarrow>
      (if Znth i days 0 = 83 \<and> Znth (i+1) days 0 = 70 then (1::int) else 0) -
      (if Znth i days 0 = 70 \<and> Znth (i+1) days 0 = 83 then 1 else 0) =
      (if Znth i days 0 = 83 then 1 else 0) -
      (if Znth (i+1) days 0 = 83 then 1 else 0)"
  proof -
    fix i :: int
    assume I: "0 \<le> i \<and> i < Zlength days - 1"
    have X: "Znth i days 0 = 83 \<or> Znth i days 0 = 70"
      using A[rule_format, of i] I by (auto; linarith)
    have Y: "Znth (i+1) days 0 = 83 \<or> Znth (i+1) days 0 = 70"
      using A[rule_format, of "i+1"] I by (auto; linarith)
    show "(if Znth i days 0 = 83 \<and> Znth (i+1) days 0 = 70 then (1::int) else 0) -
      (if Znth i days 0 = 70 \<and> Znth (i+1) days 0 = 83 then 1 else 0) =
      (if Znth i days 0 = 83 then 1 else 0) -
      (if Znth (i+1) days 0 = 83 then 1 else 0)"
      by (rule transition_pair_balance__endpoint_verdicts[OF X Y])
  qed
  have "TransitionCount days 83 70 - TransitionCount days 70 83 =
    (ZSUM i = 0 ..< Zlength days - 1.
      (if Znth i days 0 = 83 then 1 else 0) -
      (if Znth (i+1) days 0 = 83 then 1 else 0))"
    unfolding TransitionCount_def sum_range_def E
    by (subst sum_Z_range_sub[symmetric]; rule sum_Z_range_ext; rule P)
  also have "\<dots> = (if Znth 0 days 0 = 83 then 1 else 0) -
      (if Znth (Zlength days - 1) days 0 = 83 then 1 else 0)"
    by (rule endpoint_indicator_telescope__endpoint_verdicts[OF B])
  finally show ?thesis .
qed

end

end
