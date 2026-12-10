theory Coqlib
  imports Main "HOL-Library.Signed_Division" "HOL-Eisbach.Eisbach"
begin

text \<open>
  Main mirror theory for @{file "../../Rocq/compcert_lib/Coqlib.v"}.
  Z.div/Z.mod are represented by HOL div/mod.  The additional zquot/zrem
  operations represent Z.quot/Z.rem (truncation toward zero), as used by
  signed machine-integer division in Integers; these are not the same division.
\<close>

definition zquot :: "int \<Rightarrow> int \<Rightarrow> int" where
  "zquot a b = a sdiv b"

definition zrem :: "int \<Rightarrow> int \<Rightarrow> int" where
  "zrem a b = a smod b"

lemma zrem_as_difference: "zrem a b = a - zquot a b * b"
  unfolding zrem_def zquot_def
  by (rule minus_sdiv_mult_eq_smod[symmetric])

definition zpow :: "int \<Rightarrow> int \<Rightarrow> int" where
  "zpow a n = (if n < 0 then 0 else a ^ nat n)"

lemma zquot_zero_right [simp]: "zquot a 0 = 0"
  unfolding zquot_def by (rule sdiv_int_div_0)

lemma zrem_zero_right [simp]: "zrem a 0 = a"
  unfolding zrem_def by (rule smod_int_mod_0)

lemma zquot_rem_recompose: "zquot a b * b + zrem a b = a"
  unfolding zquot_def zrem_def by (rule sdiv_mult_smod_eq)

lemma zquot_pos_pos:
  assumes "0 \<le> a" "0 < b"
  shows "zquot a b = a div b"
  using assms unfolding zquot_def signed_divide_int_def
  by (auto simp: abs_of_nonneg abs_of_pos zsgn_def split: if_splits)

lemma zquot_neg_pos:
  assumes "a < 0" "0 < b"
  shows "zquot a b = - ((-a) div b)"
  using assms unfolding zquot_def signed_divide_int_def
  by (simp add: abs_of_neg abs_of_pos zsgn_def)

text \<open>
  The following methods mirror the observable proof-state behaviour of the
  public Ltac entries at the beginning of Coqlib.v.  They deliberately avoid
  an unrestricted @{method auto}: a successful call must be explained by the
  supplied inversion fact, predicate specification, equality shape, rule, or
  Presburger arithmetic respectively.
\<close>

ML_file "Support/CompCert_Inv.ML"

method_setup qcp_predicate_inv =
  \<open>(Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thms) >>
    (fn selected => fn ctxt => METHOD (fn _ =>
      HEADGOAL (QCP_CompCert_Inv.predicate_cases_tac ctxt selected)))\<close>

method_setup qcp_conjunction_inv =
  \<open>(Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thms) >>
    (fn selected => fn ctxt => METHOD (fn _ =>
      HEADGOAL (QCP_CompCert_Inv.conjunction_tac ctxt selected)))\<close>

method_setup qcp_simplified_inv =
  \<open>(Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thms) >>
    (fn selected => fn ctxt => METHOD (fn _ =>
      HEADGOAL (QCP_CompCert_Inv.simplified_fact_tac ctxt selected)))\<close>

method inv uses H =
  (qcp_predicate_inv H: H |
   qcp_conjunction_inv H: H |
   (qcp_simplified_inv H: H;
    (elim FalseE conjE)?;
    (hypsubst_thin)?;
    (rule refl)?))

method predSpec for pred :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and x :: 'a and y :: 'b uses predspec =
  (cases "pred x y"; insert predspec)

method decEq uses facts =
  (rule arg_cong |
   (insert facts; metis option.inject list.inject prod.inject sum.inject))

lemma modusponens: "P \<Longrightarrow> (P \<Longrightarrow> Q) \<Longrightarrow> Q"
  by blast

method exploit uses rule_fact =
  (rule rule_fact[THEN mp])

text \<open>Rocq's positive is represented by HOL's binary num datatype:
  xH/xO/xI correspond to One/Bit0/Bit1.  The following helpers supply the
  Pos operations imported by the source, rather than new Coqlib operations.\<close>

type_synonym positive = num

abbreviation xH :: positive where "xH \<equiv> Num.One"
abbreviation xO :: "positive \<Rightarrow> positive" where "xO p \<equiv> Num.Bit0 p"
abbreviation xI :: "positive \<Rightarrow> positive" where "xI p \<equiv> Num.Bit1 p"

definition positive_nat :: "positive \<Rightarrow> nat" where
  "positive_nat p = nat_of_num p"

lemma positive_nat_simps [simp]:
  "positive_nat xH = 1"
  "positive_nat (xO p) = 2 * positive_nat p"
  "positive_nat (xI p) = 2 * positive_nat p + 1"
  by (simp_all add: positive_nat_def)

definition positive_succ :: "positive \<Rightarrow> positive" where
  "positive_succ p = Num.inc p"

lemma positive_succ_simps [simp]:
  "positive_succ xH = xO xH"
  "positive_succ (xO p) = xI p"
  "positive_succ (xI p) = xO (positive_succ p)"
  by (simp_all add: positive_succ_def)

lemma positive_nat_pos: "0 < positive_nat p"
  by (simp add: positive_nat_def nat_of_num_pos)

lemma positive_nat_succ: "positive_nat (positive_succ p) = Suc (positive_nat p)"
  by (simp add: positive_nat_def positive_succ_def nat_of_num_inc)

lemma positive_nat_inject:
  "positive_nat p = positive_nat q \<Longrightarrow> p = q"
  by (simp add: positive_nat_def num_eq_iff)

lemma positive_nat_ge_two:
  assumes "p \<noteq> xH"
  shows "2 \<le> positive_nat p"
proof (cases p)
  case One
  then show ?thesis using assms by simp
next
  case (Bit0 q)
  have "0 < positive_nat q" by (rule positive_nat_pos)
  then show ?thesis unfolding Bit0 by simp
next
  case (Bit1 q)
  have "0 < positive_nat q" by (rule positive_nat_pos)
  then show ?thesis unfolding Bit1 by simp
qed

definition peq :: "positive \<Rightarrow> positive \<Rightarrow> bool" where
  "peq x y \<longleftrightarrow> x = y"

lemma peq_true: "(if peq x x then a else b) = a"
  by (simp add: peq_def)

lemma peq_false: "x \<noteq> y \<Longrightarrow> (if peq x y then a else b) = b"
  by (simp add: peq_def)

definition Plt :: "positive \<Rightarrow> positive \<Rightarrow> bool" where
  "Plt x y \<longleftrightarrow> positive_nat x < positive_nat y"

lemma Plt_ne: "Plt x y \<Longrightarrow> x \<noteq> y"
  by (auto simp: Plt_def)

lemma Plt_trans: "Plt x y \<Longrightarrow> Plt y z \<Longrightarrow> Plt x z"
  unfolding Plt_def by (rule less_trans)

lemma Plt_succ: "Plt x (positive_succ x)"
  by (simp add: Plt_def positive_nat_succ)

lemma Plt_trans_succ: "Plt x y \<Longrightarrow> Plt x (positive_succ y)"
  unfolding Plt_def by (simp add: positive_nat_succ)

lemma Plt_succ_inv:
  "Plt x (positive_succ y) \<Longrightarrow> Plt x y \<or> x = y"
proof -
  assume premise: "Plt x (positive_succ y)"
  from premise have le: "positive_nat x \<le> positive_nat y"
    by (simp add: Plt_def positive_nat_succ)
  show "Plt x y \<or> x = y"
  proof (cases "positive_nat x < positive_nat y")
    case True
    then show ?thesis by (simp add: Plt_def)
  next
    case False
    with le have equal: "positive_nat x = positive_nat y" by simp
    have "x = y" by (rule positive_nat_inject[OF equal])
    then show ?thesis by simp
  qed
qed

definition plt :: "positive \<Rightarrow> positive \<Rightarrow> bool" where
  "plt = Plt"

definition Ple :: "positive \<Rightarrow> positive \<Rightarrow> bool" where
  "Ple x y \<longleftrightarrow> positive_nat x \<le> positive_nat y"

lemma Ple_refl: "Ple p p" by (simp add: Ple_def)
lemma Ple_trans: "Ple p q \<Longrightarrow> Ple q r \<Longrightarrow> Ple p r"
  unfolding Ple_def by (rule order_trans)
lemma Plt_Ple: "Plt p q \<Longrightarrow> Ple p q"
  unfolding Plt_def Ple_def by simp
lemma Ple_succ: "Ple p (positive_succ p)"
  by (simp add: Ple_def positive_nat_succ)
lemma Plt_Ple_trans: "Plt p q \<Longrightarrow> Ple q r \<Longrightarrow> Plt p r"
  unfolding Plt_def Ple_def by (rule less_le_trans)
lemma Plt_strict: "\<not> Plt p p" by (simp add: Plt_def)

method extlia = (simp_all only: Plt_def Ple_def; presburger)

lemma Plt_wf: "wfp Plt"
  by (rule wfp_if_convertible_to_nat[where f=positive_nat]) (simp add: Plt_def)

fun positive_of_index :: "nat \<Rightarrow> positive" where
  "positive_of_index 0 = xH"
| "positive_of_index (Suc n) = positive_succ (positive_of_index n)"

lemma positive_nat_of_index: "positive_nat (positive_of_index n) = Suc n"
  by (induction n; simp add: positive_nat_succ)

lemma positive_of_index_inverse:
  "positive_of_index (positive_nat p - 1) = p"
proof (rule positive_nat_inject)
  show "positive_nat (positive_of_index (positive_nat p - 1)) = positive_nat p"
    using positive_nat_pos[of p] by (simp add: positive_nat_of_index)
qed

definition positive_pred :: "positive \<Rightarrow> positive" where
  "positive_pred p = positive_of_index (positive_nat p - 2)"

lemma positive_nat_pred_total:
  "positive_nat (positive_pred p) = max 1 (positive_nat p - 1)"
  using positive_nat_pos[of p]
  by (simp add: positive_pred_def positive_nat_of_index; presburger)

lemma positive_nat_pred:
  assumes "p \<noteq> xH"
  shows "positive_nat (positive_pred p) = positive_nat p - 1"
proof -
  have two: "2 \<le> positive_nat p" by (rule positive_nat_ge_two[OF assms])
  have maximum: "max 1 (positive_nat p - 1) = positive_nat p - 1"
    using two by simp
  show ?thesis using positive_nat_pred_total[of p] maximum by simp
qed

lemma Ppred_Plt: "p \<noteq> xH \<Longrightarrow> Plt (positive_pred p) p"
  using positive_nat_pred[of p] positive_nat_pos[of p]
  unfolding Plt_def by simp

text \<open>The source positive_rec uses well-founded Fix with a constant
  result type.  Its predecessor recursion is defined directly, with termination
  measured by positive_nat.\<close>

lemma positive_succ_not_one: "positive_succ p \<noteq> xH"
  by (cases p) (simp_all add: positive_succ_def)

lemma positive_pred_succ: "positive_pred (positive_succ p) = p"
proof (rule positive_nat_inject)
  show "positive_nat (positive_pred (positive_succ p)) = positive_nat p"
    using positive_nat_pos[of p]
    by (simp add: positive_nat_pred_total positive_nat_succ max_def)
qed

context
  fixes base :: 'a
    and f :: "positive \<Rightarrow> 'a \<Rightarrow> 'a"
begin

function positive_rec :: "positive \<Rightarrow> 'a" where
  "positive_rec p =
    (if p = xH then base else f (positive_pred p) (positive_rec (positive_pred p)))"
  by pat_completeness auto
termination
  by (relation "measure positive_nat")
     (auto intro: Ppred_Plt[unfolded Plt_def])

declare positive_rec.simps [simp del]

lemma unroll_positive_rec:
  "positive_rec p =
   (if p = xH then base else f (positive_pred p) (positive_rec (positive_pred p)))"
  by (rule positive_rec.simps)

lemma positive_rec_base: "positive_rec xH = base"
  by (subst positive_rec.simps) simp

lemma positive_rec_succ:
  "positive_rec (positive_succ p) = f p (positive_rec p)"
  by (subst positive_rec.simps) (simp add: positive_succ_not_one positive_pred_succ)

end

lemma positive_Peano_ind:
  assumes base: "P xH" and step: "\<And>p. P p \<Longrightarrow> P (positive_succ p)"
  shows "P p"
proof -
  have all: "\<And>n. P (positive_of_index n)"
  proof -
    fix n
    show "P (positive_of_index n)"
      by (induction n; simp add: base step)
  qed
  show ?thesis using all[of "positive_nat p - 1"] positive_of_index_inverse[of p]
    by simp
qed

definition zeq :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "zeq x y \<longleftrightarrow> x = y"

lemma zeq_true: "(if zeq x x then a else b) = a"
  by (simp add: zeq_def)

lemma zeq_false: "x \<noteq> y \<Longrightarrow> (if zeq x y then a else b) = b"
  by (simp add: zeq_def)

definition zlt :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "zlt x y \<longleftrightarrow> x < y"

lemma zlt_true: "x < y \<Longrightarrow> (if zlt x y then a else b) = a"
  by (simp add: zlt_def)

lemma zlt_false: "x \<ge> y \<Longrightarrow> (if zlt x y then a else b) = b"
  by (simp add: zlt_def)

definition zle :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "zle x y \<longleftrightarrow> x \<le> y"

lemma zle_true: "x \<le> y \<Longrightarrow> (if zle x y then a else b) = a"
  by (simp add: zle_def)

lemma zle_false: "x > y \<Longrightarrow> (if zle x y then a else b) = b"
  by (simp add: zle_def)

definition two_power_nat :: "nat \<Rightarrow> int" where
  "two_power_nat n = 2 ^ n"

definition two_p :: "int \<Rightarrow> int" where
  "two_p n = (if n < 0 then 0 else 2 ^ nat n)"

lemma two_power_nat_O: "two_power_nat 0 = 1"
  by (simp add: two_power_nat_def)

lemma two_power_nat_pos: "0 < two_power_nat n"
  by (simp add: two_power_nat_def)

lemma two_power_nat_two_p: "two_power_nat n = two_p (int n)"
  by (simp add: two_power_nat_def two_p_def)

lemma two_p_monotone:
  assumes "0 \<le> x" "x \<le> y"
  shows "two_p x \<le> two_p y"
proof -
  from assms have nat_order: "nat x \<le> nat y" by simp
  show ?thesis using nat_order assms
    by (simp add: two_p_def power_increasing)
qed

lemma two_p_monotone_strict:
  assumes "0 \<le> x" "x < y"
  shows "two_p x < two_p y"
proof -
  from assms have nat_order: "nat x < nat y" by simp
  show ?thesis using nat_order assms
    by (simp add: two_p_def power_strict_increasing)
qed

lemma two_p_strict:
  assumes "0 \<le> x"
  shows "x < two_p x"
proof -
  have int_power: "\<And>n. int n < (2::int)^n"
  proof -
    fix n
    show "int n < (2::int)^n"
    proof (induction n)
      case 0
      then show ?case by simp
    next
      case (Suc n)
      have positive: "0 < (2::int)^n" by simp
      show ?case using Suc.IH positive by (simp add: power_Suc; linarith)
    qed
  qed
  have cast: "int (nat x) = x" using assms by simp
  show ?thesis using int_power[of "nat x"] cast assms
    by (simp add: two_p_def)
qed

lemma two_p_strict_2:
  assumes "0 \<le> x"
  shows "2*x - 1 < two_p x"
proof (cases "x = 0")
  case True
  then show ?thesis by (simp add: two_p_def)
next
  case False
  with assms have one: "1 \<le> x" by simp
  have base: "x < two_p x" by (rule two_p_strict[OF assms])
  have previous: "x - 1 < two_p (x - 1)" by (rule two_p_strict) (use one in simp)
  have step: "two_p x = 2 * two_p (x - 1)"
    using one by (simp add: two_p_def nat_diff_distrib power_Suc[symmetric])
  show ?thesis using previous step by linarith
qed

lemma Zmin_spec: "min x y = (if zlt x y then x else y)"
  by (simp add: zlt_def min_def)

lemma Zmax_spec: "max x y = (if zlt y x then x else y)"
  by (simp add: zlt_def max_def)

lemma Zmax_bound_l:
  fixes x y z :: int
  assumes "x \<le> y"
  shows "x \<le> max y z"
  using assms order_trans[of x y "max y z"] by simp

lemma Zmax_bound_r:
  fixes x y z :: int
  assumes "x \<le> z"
  shows "x \<le> max y z"
  using assms order_trans[of x z "max y z"] by simp

lemma Zmod_unique:
  fixes x y a b :: int
  assumes equation: "x = a*y + b" and range: "0 \<le> b" "b < y"
  shows "x mod y = b"
proof -
  have positive: "0 < y" by (rule le_less_trans[OF range(1) range(2)])
  show ?thesis unfolding equation
    using range positive by (simp add: mod_add_left_eq mod_pos_pos_trivial)
qed

lemma Zdiv_unique:
  fixes x y a b :: int
  assumes equation: "x = a*y + b" and range: "0 \<le> b" "b < y"
  shows "x div y = a"
proof -
  have positive: "0 < y" by (rule le_less_trans[OF range(1) range(2)])
  show ?thesis unfolding equation
    using range positive by (simp add: add.commute div_pos_pos_trivial)
qed

lemma Zdiv_Zdiv:
  fixes a b c :: int
  assumes "0 < b" "0 < c"
  shows "(a div b) div c = a div (b*c)"
  using assms by (simp add: zdiv_zmult2_eq)

lemma Zdiv_interval_1:
  fixes lo hi a b :: int
  assumes "lo \<le> 0" "0 < hi" "0 < b"
    and range: "lo*b \<le> a" "a < hi*b"
  shows "lo \<le> a div b \<and> a div b < hi"
proof -
  have decomposition: "a div b * b + a mod b = a"
    by (rule div_mult_mod_eq)
  have remainder: "0 \<le> a mod b" "a mod b < b"
    using assms(3) by simp_all
  have b_nonneg: "0 \<le> b" using assms(3) by simp
  have lower: "lo \<le> a div b"
  proof (rule ccontr)
    assume "\<not> lo \<le> a div b"
    then have "a div b \<le> lo - 1" by simp
    then have quotient_bound: "a div b \<le> lo - 1" .
    have qmult: "a div b * b \<le> (lo - 1)*b"
      by (rule mult_right_mono[OF quotient_bound b_nonneg])
    have strict:
      "a div b * b + a mod b < (lo - 1)*b + b"
      by (rule add_le_less_mono[OF qmult remainder(2)])
    have boundary: "(lo - 1)*b + b = lo*b" by (simp add: algebra_simps)
    show False using decomposition strict boundary range(1) by simp
  qed
  have upper: "a div b < hi"
  proof (rule ccontr)
    assume "\<not> a div b < hi"
    then have quotient_bound: "hi \<le> a div b" by simp
    have "hi*b \<le> (a div b)*b"
      by (rule mult_right_mono[OF quotient_bound b_nonneg])
    moreover have "a div b * b \<le> a div b * b + a mod b"
    proof -
      have "a div b * b + 0 \<le> a div b * b + a mod b"
        by (rule add_left_mono[OF remainder(1)])
      then show ?thesis by simp
    qed
    ultimately have "hi*b \<le> a div b * b + a mod b"
      by (rule order_trans)
    then show False using decomposition range(2) by simp
  qed
  show ?thesis using lower upper by blast
qed

lemma Zdiv_interval_2:
  fixes lo hi a b :: int
  assumes range: "lo \<le> a" "a \<le> hi"
    and signs: "lo \<le> 0" "0 \<le> hi" "0 < b"
  shows "lo \<le> a div b \<and> a div b \<le> hi"
proof -
  have one_le: "1 \<le> b" using signs(3) by simp
  have lower_product: "lo*b \<le> lo*1"
    by (rule mult_left_mono_neg[OF one_le signs(1)])
  have lower_scaled: "lo*b \<le> a"
    using lower_product range(1) by simp
  have hi1_nonneg: "0 \<le> hi+1" using signs(2) by simp
  have hi1_pos: "0 < hi+1" using signs(2) by simp
  have upper_product: "(hi+1)*1 \<le> (hi+1)*b"
    by (rule mult_left_mono[OF one_le hi1_nonneg])
  have upper_scaled: "a < (hi+1)*b"
    using range(2) upper_product by simp
  from Zdiv_interval_1[OF signs(1) hi1_pos signs(3) lower_scaled upper_scaled]
  show ?thesis using signs by simp
qed

lemma Zmod_recombine:
  fixes x a b :: int
  assumes "0 < a" "0 < b"
  shows "x mod (a*b) = (x div b mod a)*b + x mod b"
proof -
  have decomposition1: "x div b * b + x mod b = x"
    by (rule div_mult_mod_eq)
  have decomposition2: "(x div b div a)*a + (x div b mod a) = x div b"
    by (rule div_mult_mod_eq)
  have r1_lo: "0 \<le> x div b mod a" and r1_hi: "x div b mod a < a"
    using assms by simp_all
  have r2_lo: "0 \<le> x mod b" and r2_hi: "x mod b < b"
    using assms by simp_all
  have remainder_lo: "0 \<le> (x div b mod a)*b + x mod b"
    using assms r1_lo r2_lo by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
  have r1_le: "x div b mod a \<le> a-1" using r1_hi by simp
  have scaled_le: "(x div b mod a)*b \<le> (a-1)*b"
    by (rule mult_right_mono[OF r1_le]) (use assms in simp)
  have remainder_hi: "(x div b mod a)*b + x mod b < a*b"
  proof -
    have "(x div b mod a)*b + x mod b < (x div b mod a)*b + b"
      using r2_hi by simp
    also have "... = (x div b mod a + 1)*b" by (simp add: algebra_simps)
    also have "... \<le> a*b"
    proof -
      have step_le: "x div b mod a + 1 \<le> a" using r1_hi by simp
      have b_nonneg: "0 \<le> b" using assms(2) by simp
      show ?thesis by (rule mult_right_mono[OF step_le b_nonneg])
    qed
    finally show ?thesis .
  qed
  have equation:
    "x = (x div b div a) * (a*b) + ((x div b mod a)*b + x mod b)"
  proof -
    have "x = (x div b)*b + x mod b" using decomposition1 by simp
    also have "... = ((x div b div a)*a + (x div b mod a))*b + x mod b"
      using decomposition2 by simp
    also have "... = (x div b div a) * (a*b) +
      ((x div b mod a)*b + x mod b)"
      by (simp only: distrib_right mult.assoc add.assoc)
    finally show ?thesis .
  qed
  show ?thesis
    by (rule Zmod_unique[OF equation remainder_lo remainder_hi])
qed

lemma Zdivide_interval:
  fixes a b c :: int
  assumes "0 < c" "0 \<le> a" "a < b" "c dvd a" "c dvd b"
  shows "0 \<le> a \<and> a \<le> b-c"
proof -
  from assms(4) obtain x where a_raw: "a = c*x"
    unfolding dvd_def by blast
  from assms(5) obtain y where b_raw: "b = c*y"
    unfolding dvd_def by blast
  have a_value: "a=x*c" using a_raw by (simp add: mult.commute)
  have b_value: "b=y*c" using b_raw by (simp add: mult.commute)
  from assms a_value b_value have xy: "x < y"
    by (simp add: mult_less_cancel_right_pos)
  then have step: "x \<le> y-1" by simp
  have c_nonneg: "0 \<le> c" using assms(1) by simp
  have "x*c \<le> (y-1)*c" by (rule mult_right_mono[OF step c_nonneg])
  then show ?thesis using assms a_value b_value by (simp add: algebra_simps)
qed

lemma Z_to_nat_neg: "n \<le> 0 \<Longrightarrow> nat n = 0"
  by simp

lemma Z_to_nat_max: "int (nat z) = max z 0"
  by (cases "0 \<le> z") simp_all

definition align :: "int \<Rightarrow> int \<Rightarrow> int" where
  "align n amount = ((n + amount - 1) div amount) * amount"

lemma align_le:
  assumes "0 < amount"
  shows "n \<le> align n amount"
proof -
  have decomposition:
    "(n+amount-1) div amount * amount + (n+amount-1) mod amount = n+amount-1"
    by (rule div_mult_mod_eq)
  have remainder: "0 \<le> (n+amount-1) mod amount"
    "(n+amount-1) mod amount < amount" using assms by simp_all
  show ?thesis unfolding align_def using decomposition remainder by linarith
qed

lemma align_divides: "0 < amount \<Longrightarrow> amount dvd align n amount"
  unfolding align_def by (simp add: dvd_def ac_simps)

definition option_eq :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
  'a option \<Rightarrow> 'a option \<Rightarrow> bool" where
  "option_eq eqA x y \<longleftrightarrow> (case (x,y) of
    (None,None) \<Rightarrow> True
  | (Some a,Some b) \<Rightarrow> eqA a b
  | _ \<Rightarrow> False)"

definition option_rel :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
  'a option \<Rightarrow> 'b option \<Rightarrow> bool" where
  "option_rel R x y \<longleftrightarrow> rel_option R x y"

lemma option_rel_none: "option_rel R None None"
  by (simp add: option_rel_def)

lemma option_rel_some: "R x y \<Longrightarrow> option_rel R (Some x) (Some y)"
  by (simp add: option_rel_def)

definition option_map :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a option \<Rightarrow> 'b option" where
  "option_map f x = map_option f x"

definition sum_left_map :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a + 'c) \<Rightarrow> ('b + 'c)" where
  "sum_left_map f x = map_sum f id x"

definition nth_error :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "nth_error xs n = (if n < length xs then Some (xs ! n) else None)"

lemma nth_error_Nil [simp]: "nth_error [] n = None"
  by (simp add: nth_error_def)

lemma nth_error_Cons_0 [simp]: "nth_error (x # xs) 0 = Some x"
  by (simp add: nth_error_def)

lemma nth_error_Cons_Suc [simp]:
  "nth_error (x # xs) (Suc n) = nth_error xs n"
  by (simp add: nth_error_def)

lemma nth_error_in:
  "nth_error xs n = Some x \<Longrightarrow> x \<in> set xs"
proof (induction n arbitrary: xs)
  case 0
  then show ?case by (cases xs; auto)
next
  case (Suc n)
  then show ?case by (cases xs; auto)
qed

lemma nth_error_nil: "nth_error ([] :: 'a list) n = None"
  by simp

text \<open>The source accumulator recursion is written in closed form;
  the Nil and Cons equations below recover its recursive interface.\<close>

definition list_length_z_aux :: "'a list \<Rightarrow> int \<Rightarrow> int" where
  "list_length_z_aux xs acc = acc + int (length xs)"

lemma list_length_z_aux_Nil [simp]: "list_length_z_aux [] acc = acc"
  by (simp add: list_length_z_aux_def)

lemma list_length_z_aux_Cons [simp]:
  "list_length_z_aux (x # xs) acc = list_length_z_aux xs (acc + 1)"
  by (simp add: list_length_z_aux_def)

lemma list_length_z_aux_closed:
  "list_length_z_aux xs acc = acc + int (length xs)"
  by (simp add: list_length_z_aux_def)

lemma list_length_z_aux_shift:
  "list_length_z_aux xs n = list_length_z_aux xs m + (n-m)"
  by (simp add: list_length_z_aux_closed)

definition list_length_z :: "'a list \<Rightarrow> int" where
  "list_length_z xs = list_length_z_aux xs 0"

lemma list_length_z_cons:
  "list_length_z (x # xs) = list_length_z xs + 1"
  unfolding list_length_z_def
  using list_length_z_aux_shift[of xs 1 0] by simp

lemma list_length_z_pos: "0 \<le> list_length_z xs"
  by (simp add: list_length_z_def list_length_z_aux_closed)

lemma list_length_z_map: "list_length_z (map f xs) = list_length_z xs"
  by (simp add: list_length_z_def list_length_z_aux_closed)

fun list_nth_z :: "'a list \<Rightarrow> int \<Rightarrow> 'a option" where
  "list_nth_z [] n = None"
| "list_nth_z (x # xs) n = (if n = 0 then Some x else list_nth_z xs (n-1))"

lemma list_nth_z_in:
  "list_nth_z xs n = Some x \<Longrightarrow> x \<in> set xs"
  by (induction xs arbitrary: n; auto split: if_splits)

lemma list_nth_z_map:
  "list_nth_z (map f xs) n = option_map f (list_nth_z xs n)"
  by (induction xs arbitrary: n; auto simp: option_map_def split: if_splits)

lemma list_nth_z_range:
  assumes "list_nth_z xs n = Some x"
  shows "0 \<le> n \<and> n < list_length_z xs"
  using assms
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  show ?case
  proof (cases "n = 0")
    case True
    then show ?thesis using list_length_z_pos[of xs]
      by (simp add: list_length_z_cons)
  next
    case False
    from Cons.prems False have tail: "list_nth_z xs (n-1) = Some x" by simp
    from Cons.IH[OF tail] show ?thesis
      by (simp add: list_length_z_cons; linarith)
  qed
qed

definition list_incl :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "list_incl xs ys \<longleftrightarrow> set xs \<subseteq> set ys"

lemma incl_cons_inv: "list_incl (x # xs) ys \<Longrightarrow> list_incl xs ys"
  unfolding list_incl_def by auto

lemma incl_app_inv_l: "list_incl (xs @ ys) zs \<Longrightarrow> list_incl xs zs"
  unfolding list_incl_def by auto

lemma incl_app_inv_r: "list_incl (xs @ ys) zs \<Longrightarrow> list_incl ys zs"
  unfolding list_incl_def by auto

lemma incl_same_head:
  "list_incl xs ys \<Longrightarrow> list_incl (x # xs) (x # ys)"
  unfolding list_incl_def by auto

lemma list_map_exten:
  "(\<And>x. x \<in> set xs \<Longrightarrow> f x = g x) \<Longrightarrow> map g xs = map f xs"
  by (induction xs; auto)

lemma list_map_compose: "map g (map f xs) = map (\<lambda>x. g (f x)) xs"
  by (induction xs; simp)

lemma list_map_identity: "map (\<lambda>x. x) xs = xs"
  by (induction xs; simp)

lemma list_map_nth:
  "nth_error (map f xs) n = option_map f (nth_error xs n)"
proof (induction n arbitrary: xs)
  case 0
  then show ?case by (cases xs; simp add: option_map_def)
next
  case (Suc n)
  then show ?case by (cases xs; simp add: option_map_def)
qed

lemma list_length_map: "length (map f xs) = length xs"
  by simp

lemma list_in_map_inv:
  "y \<in> set (map f xs) \<Longrightarrow> \<exists>x. y = f x \<and> x \<in> set xs"
  by auto

lemma list_append_map: "map f (xs @ ys) = map f xs @ map f ys"
  by simp

lemma list_append_map_inv:
  assumes "map f xs = m1 @ m2"
  shows "\<exists>l1 l2. map f l1 = m1 \<and> map f l2 = m2 \<and> xs = l1 @ l2"
  using assms
proof (induction m1 arbitrary: xs)
  case Nil
  then show ?case by auto
next
  case (Cons y ys)
  then obtain x xt where shape: "xs = x # xt" by (cases xs; auto)
  from Cons.prems shape have head: "f x = y" and tail: "map f xt = ys @ m2" by simp_all
  from Cons.IH[OF tail] obtain l1 l2 where parts:
    "map f l1 = ys" "map f l2 = m2" "xt = l1 @ l2" by blast
  show ?case using shape head parts by (intro exI[of _ "x#l1"] exI[of _ l2]) simp
qed

context
  fixes f :: "'a \<Rightarrow> 'b \<Rightarrow> 'b"
begin

fun list_fold_left :: "'b \<Rightarrow> 'a list \<Rightarrow> 'b" where
  "list_fold_left acc [] = acc"
| "list_fold_left acc (x # xs) = list_fold_left (f x acc) xs"

definition list_fold_right :: "'a list \<Rightarrow> 'b \<Rightarrow> 'b" where
  "list_fold_right xs base = list_fold_left base (rev xs)"

lemma list_fold_left_app:
  "list_fold_left acc (xs @ ys) = list_fold_left (list_fold_left acc xs) ys"
  by (induction xs arbitrary: acc; simp)

lemma list_fold_right_eq:
  "list_fold_right xs base = (case xs of [] \<Rightarrow> base | x#xt \<Rightarrow> f x (list_fold_right xt base))"
  unfolding list_fold_right_def
  by (cases xs; simp add: list_fold_left_app)

lemma list_fold_right_spec:
  "list_fold_right xs base = foldr f xs base"
  by (induction xs; simp add: list_fold_right_eq)

end

lemma in_cns: "x \<in> set (y # xs) \<longleftrightarrow> y = x \<or> x \<in> set xs"
  by auto

lemma in_app: "x \<in> set (xs @ ys) \<longleftrightarrow> x \<in> set xs \<or> x \<in> set ys"
  by simp

lemma list_in_insert:
  "x \<in> set (xs @ ys) \<Longrightarrow> x \<in> set (xs @ y # ys)"
  by auto

definition list_disjoint :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "list_disjoint xs ys \<longleftrightarrow> set xs \<inter> set ys = {}"

lemma list_disjoint_cons_l:
  "list_disjoint xs ys \<Longrightarrow> x \<notin> set ys \<Longrightarrow>
   list_disjoint (x # xs) ys"
  unfolding list_disjoint_def by auto

lemma list_disjoint_cons_r:
  "list_disjoint xs ys \<Longrightarrow> x \<notin> set xs \<Longrightarrow>
   list_disjoint xs (x # ys)"
  unfolding list_disjoint_def by auto

lemma list_disjoint_cons_left:
  "list_disjoint (x # xs) ys \<Longrightarrow> list_disjoint xs ys"
  unfolding list_disjoint_def by auto

lemma list_disjoint_cons_right:
  "list_disjoint xs (y # ys) \<Longrightarrow> list_disjoint xs ys"
  unfolding list_disjoint_def by auto

lemma list_disjoint_notin:
  "list_disjoint xs ys \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<notin> set ys"
  unfolding list_disjoint_def by auto

lemma list_disjoint_sym:
  "list_disjoint xs ys \<Longrightarrow> list_disjoint ys xs"
  unfolding list_disjoint_def by (simp add: inf_commute)

fun list_disjoint_dec ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "list_disjoint_dec D [] ys = True"
| "list_disjoint_dec D (x # xs) ys =
    (if list_ex (D x) ys then False else list_disjoint_dec D xs ys)"

lemma list_disjoint_dec_correct:
  assumes D: "\<And>x y. D x y \<longleftrightarrow> x = y"
  shows "list_disjoint_dec D xs ys \<longleftrightarrow> list_disjoint xs ys"
  using D by (induction xs) (auto simp: list_ex_iff list_disjoint_def)

definition list_equiv :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "list_equiv xs ys \<longleftrightarrow> set xs = set ys"

definition list_norepet :: "'a list \<Rightarrow> bool" where
  "list_norepet xs \<longleftrightarrow> distinct xs"

lemma list_norepet_nil: "list_norepet []"
  by (simp add: list_norepet_def)

lemma list_norepet_cons:
  "x \<notin> set xs \<Longrightarrow> list_norepet xs \<Longrightarrow> list_norepet (x # xs)"
  by (simp add: list_norepet_def)

lemma list_norepet_iff_distinct: "list_norepet xs \<longleftrightarrow> distinct xs"
  by (simp add: list_norepet_def)

fun list_norepet_dec :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> bool" where
  "list_norepet_dec D [] = True"
| "list_norepet_dec D (x # xs) =
    (if list_norepet_dec D xs then \<not> list_ex (D x) xs else False)"

lemma list_norepet_dec_correct:
  assumes D: "\<And>x y. D x y \<longleftrightarrow> x = y"
  shows "list_norepet_dec D xs \<longleftrightarrow> list_norepet xs"
  using D by (induction xs) (auto simp: list_ex_iff list_norepet_def)

lemma list_map_norepet:
  assumes nr: "list_norepet xs"
    and injective: "\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set xs \<Longrightarrow>
      x \<noteq> y \<Longrightarrow> f x \<noteq> f y"
  shows "list_norepet (map f xs)"
proof -
  from nr have distinct: "distinct xs" using list_norepet_iff_distinct by blast
  have inj: "inj_on f (set xs)"
    unfolding inj_on_def using injective by blast
  have "distinct (map f xs)" using distinct inj by (simp add: distinct_map)
  then show ?thesis using list_norepet_iff_distinct by blast
qed

lemma list_norepet_append_commut:
  "list_norepet (xs @ ys) \<Longrightarrow> list_norepet (ys @ xs)"
  unfolding list_norepet_iff_distinct
  by (simp add: distinct_append disjoint_iff_not_equal; blast)

lemma list_norepet_app:
  "list_norepet (xs @ ys) \<longleftrightarrow>
   (list_norepet xs \<and> list_norepet ys \<and> list_disjoint xs ys)"
  unfolding list_norepet_iff_distinct list_disjoint_def
  by (auto simp: distinct_append)

lemma list_norepet_append:
  "list_norepet xs \<Longrightarrow> list_norepet ys \<Longrightarrow>
   list_disjoint xs ys \<Longrightarrow> list_norepet (xs @ ys)"
  using list_norepet_app by blast

lemma list_norepet_append_right:
  "list_norepet (xs @ ys) \<Longrightarrow> list_norepet ys"
  using list_norepet_app by blast

lemma list_norepet_append_left:
  "list_norepet (xs @ ys) \<Longrightarrow> list_norepet xs"
  using list_norepet_app by blast

lemma list_norepet_rev:
  "list_norepet xs \<Longrightarrow> list_norepet (rev xs)"
  unfolding list_norepet_iff_distinct by simp

inductive is_tail :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  is_tail_refl: "is_tail xs xs"
| is_tail_cons: "is_tail xs ys \<Longrightarrow> is_tail xs (y # ys)"

lemma is_tail_iff_append:
  "is_tail xs ys \<longleftrightarrow> (\<exists>pre. ys = pre @ xs)"
proof
  assume tail: "is_tail xs ys"
  from tail show "\<exists>pre. ys = pre @ xs"
  proof induction
    case is_tail_refl
    then show ?case by (intro exI[of _ "[]"]) simp
  next
    case (is_tail_cons xs ys y)
    then obtain pre where "ys = pre @ xs" by blast
    then show ?case by (intro exI[of _ "y#pre"]) simp
  qed
next
  assume "\<exists>pre. ys = pre @ xs"
  then obtain pre where shape: "ys = pre @ xs" by blast
  show "is_tail xs ys" unfolding shape
    by (induction pre; auto intro: is_tail.intros)
qed

lemma is_tail_in:
  "is_tail (x # xs) ys \<Longrightarrow> x \<in> set ys"
  unfolding is_tail_iff_append by auto

lemma is_tail_cons_left:
  "is_tail (x # xs) ys \<Longrightarrow> is_tail xs ys"
  unfolding is_tail_iff_append by auto

lemma is_tail_incl:
  "is_tail xs ys \<Longrightarrow> list_incl xs ys"
  unfolding is_tail_iff_append list_incl_def by auto

lemma is_tail_trans:
  "is_tail xs ys \<Longrightarrow> is_tail ys zs \<Longrightarrow> is_tail xs zs"
  unfolding is_tail_iff_append by auto

context
  fixes P :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
begin

definition list_forall2 :: "'a list \<Rightarrow> 'b list \<Rightarrow> bool" where
  "list_forall2 xs ys \<longleftrightarrow> list_all2 P xs ys"

lemma list_forall2_nil: "list_forall2 [] []"
  by (simp add: list_forall2_def)

lemma list_forall2_cons:
  "P a b \<Longrightarrow> list_forall2 xs ys \<Longrightarrow>
   list_forall2 (a # xs) (b # ys)"
  by (simp add: list_forall2_def)

lemma list_forall2_app:
  "list_forall2 xs ys \<Longrightarrow> list_forall2 xs' ys' \<Longrightarrow>
   list_forall2 (xs @ xs') (ys @ ys')"
  by (simp add: list_forall2_def list_all2_appendI)

lemma list_forall2_length:
  "list_forall2 xs ys \<Longrightarrow> length xs = length ys"
  by (simp add: list_forall2_def list_all2_conv_all_nth)

lemma list_forall2_in_left:
  "list_forall2 xs ys \<Longrightarrow> x \<in> set xs \<Longrightarrow>
   \<exists>y \<in> set ys. P x y"
  unfolding list_forall2_def
  by (induction rule: list_all2_induct) auto

lemma list_forall2_in_right:
  "list_forall2 xs ys \<Longrightarrow> y \<in> set ys \<Longrightarrow>
   \<exists>x \<in> set xs. P x y"
  unfolding list_forall2_def
  by (induction rule: list_all2_induct) auto

end

lemma list_forall2_imply:
  assumes relation: "list_forall2 P xs ys"
    and implication:
      "\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow> P x y \<Longrightarrow> Q x y"
  shows "list_forall2 Q xs ys"
  using relation implication unfolding list_forall2_def
proof induction
  case Nil
  then show ?case by simp
next
  case (Cons a xs b ys)
  have head: "Q a b"
    using Cons.prems Cons.hyps by auto
  have tail: "list_all2 Q xs ys"
    apply (rule Cons.IH)
    using Cons.prems by auto
  show ?case using head tail by simp
qed

fun list_drop :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "list_drop 0 xs = xs"
| "list_drop (Suc n) [] = []"
| "list_drop (Suc n) (x # xs) = list_drop n xs"

lemma list_drop_eq_drop: "list_drop n xs = drop n xs"
proof (induction n arbitrary: xs)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (cases xs; simp)
qed

lemma list_drop_incl: "x \<in> set (list_drop n xs) \<Longrightarrow> x \<in> set xs"
  unfolding list_drop_eq_drop by (meson in_set_dropD)

lemma list_drop_norepet:
  "list_norepet xs \<Longrightarrow> list_norepet (list_drop n xs)"
  unfolding list_norepet_iff_distinct list_drop_eq_drop by simp

lemma list_map_drop: "list_drop n (map f xs) = map f (list_drop n xs)"
  unfolding list_drop_eq_drop by (rule drop_map)

text \<open>Support: retain the proposition carried by the selected source branch.
  A Boolean alone represents only the tag, not its proof payload.\<close>
definition sumbool_valid :: "bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "sumbool_valid P Q b \<longleftrightarrow> (if b then P else Q)"

definition proj_sumbool :: "bool \<Rightarrow> bool" where
  "proj_sumbool b = b"

lemma proj_sumbool_true:
  "sumbool_valid P Q b \<Longrightarrow> proj_sumbool b \<Longrightarrow> P"
  by (simp add: proj_sumbool_def sumbool_valid_def)

lemma proj_sumbool_is_true:
  "sumbool_valid P (\<not>P) b \<Longrightarrow> P \<Longrightarrow> proj_sumbool b"
  by (auto simp: proj_sumbool_def sumbool_valid_def split: if_splits)

context
  fixes dec_eq :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes dec_eq_valid: "\<And>x y. sumbool_valid (x = y) (x \<noteq> y) (dec_eq x y)"
begin

lemma dec_eq_true: "(if dec_eq x x then a else b) = a"
  using dec_eq_valid[of x x] by (auto simp: sumbool_valid_def split: if_splits)
lemma dec_eq_false: "x \<noteq> y \<Longrightarrow> (if dec_eq x y then a else b) = b"
  using dec_eq_valid[of x y] by (auto simp: sumbool_valid_def split: if_splits)
lemma dec_eq_sym:
  "(if dec_eq x y then a else b) = (if dec_eq y x then a else b)"
  using dec_eq_valid[of x y] dec_eq_valid[of y x]
  by (auto simp: sumbool_valid_def split: if_splits)

end

context
  fixes P dec :: bool
  assumes dec_valid: "sumbool_valid P (\<not>P) dec"
begin

lemma pred_dec_true: "P \<Longrightarrow> (if dec then a else b) = a"
  using dec_valid by (auto simp: sumbool_valid_def split: if_splits)
lemma pred_dec_false: "\<not>P \<Longrightarrow> (if dec then a else b) = b"
  using dec_valid by (auto simp: sumbool_valid_def split: if_splits)

end

context
  fixes ordA :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ordB :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
begin

inductive lex_ord :: "('a*'b) \<Rightarrow> ('a*'b) \<Rightarrow> bool" where
  lex_ord_left: "ordA a1 a2 \<Longrightarrow> lex_ord (a1,b1) (a2,b2)"
| lex_ord_right: "ordB b1 b2 \<Longrightarrow> lex_ord (a,b1) (a,b2)"

lemma lex_ord_iff:
  "lex_ord (a,b) (c,d) \<longleftrightarrow>
   (ordA a c \<or> (a = c \<and> ordB b d))"
  by (auto elim: lex_ord.cases intro: lex_ord.intros)

lemma wf_lex_ord:
  assumes A: "wfp ordA" and B: "wfp ordB"
  shows "wfp lex_ord"
proof -
  let ?A = "{(x,y). ordA x y}"
  let ?B = "{(x,y). ordB x y}"
  have relation:
    "{(x,y). lex_ord x y} = ?A <*lex*> ?B"
    by (rule set_eqI; auto simp: lex_ord_iff split: prod.splits)
  from A B have "wf (?A <*lex*> ?B)"
    unfolding wfp_def by (rule wf_lex_prod)
  then show ?thesis unfolding wfp_def relation .
qed

lemma transitive_lex_ord:
  assumes A: "transp ordA" and B: "transp ordB"
  shows "transp lex_ord"
  unfolding transp_def
proof (intro allI impI)
  fix x y z
  assume xy: "lex_ord x y" and yz: "lex_ord y z"
  have At: "\<And>a b c. ordA a b \<Longrightarrow> ordA b c \<Longrightarrow> ordA a c"
    using A unfolding transp_def by blast
  have Bt: "\<And>a b c. ordB a b \<Longrightarrow> ordB b c \<Longrightarrow> ordB a c"
    using B unfolding transp_def by blast
  show "lex_ord x z"
    using xy yz by (elim lex_ord.cases; auto intro: lex_ord.intros At Bt)
qed

end

datatype (plugins del: "quickcheck") 'a nlist = nbase 'a | ncons 'a "'a nlist"

fun nfirst :: "'a nlist \<Rightarrow> 'a" where
  "nfirst (nbase x) = x"
| "nfirst (ncons x xs) = x"

fun nlast :: "'a nlist \<Rightarrow> 'a" where
  "nlast (nbase x) = x"
| "nlast (ncons x xs) = nlast xs"

fun nIn :: "'a \<Rightarrow> 'a nlist \<Rightarrow> bool" where
  "nIn x (nbase y) \<longleftrightarrow> y = x"
| "nIn x (ncons y ys) \<longleftrightarrow> y = x \<or> nIn x ys"

inductive nlist_forall2 :: "('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow>
  'a nlist \<Rightarrow> 'b nlist \<Rightarrow> bool" for R where
  nbase_forall2: "R a b \<Longrightarrow> nlist_forall2 R (nbase a) (nbase b)"
| ncons_forall2:
    "R a b \<Longrightarrow> nlist_forall2 R xs ys \<Longrightarrow>
     nlist_forall2 R (ncons a xs) (ncons b ys)"

lemma nlist_forall2_imply:
  assumes relation: "nlist_forall2 P xs ys"
    and implication:
      "\<And>x y. nIn x xs \<Longrightarrow> nIn y ys \<Longrightarrow> P x y \<Longrightarrow> Q x y"
  shows "nlist_forall2 Q xs ys"
  using relation implication
proof (induction rule: nlist_forall2.induct)
  case (nbase_forall2 a b)
  then show ?case by (auto intro: nlist_forall2.intros)
next
  case (ncons_forall2 a b xs ys)
  have head: "Q a b" using ncons_forall2.prems ncons_forall2.hyps by auto
  have tail: "nlist_forall2 Q xs ys"
    by (rule ncons_forall2.IH) (use ncons_forall2.prems in auto)
  show ?case by (rule nlist_forall2.ncons_forall2[OF head tail])
qed

end
