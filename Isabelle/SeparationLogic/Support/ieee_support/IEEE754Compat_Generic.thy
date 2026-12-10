theory IEEE754Compat_Generic
  imports "./IEEE754Compat_Core"
begin

lemma qcp_round_int_floor_ceiling:
  "floor x \<le> qcp_round_int m x \<and> qcp_round_int m x \<le> ceiling x"
proof -
  have bounds: "floor x \<le> ceiling x" by simp
  show ?thesis
    using bounds
    by (cases m; simp add: qcp_round_int_def Let_def; split; simp)
qed

lemma qcp_round_int_error:
  "\<bar>of_int (qcp_round_int m x) - x\<bar> \<le> (1::real)"
proof -
  have rounded:
    "floor x \<le> qcp_round_int m x \<and> qcp_round_int m x \<le> ceiling x"
    by (rule qcp_round_int_floor_ceiling)
  have floor_lower: "x - 1 < of_int (floor x)"
    using floor_correct[of x] by simp
  have ceiling_upper: "of_int (ceiling x) < x + 1"
    using ceiling_correct[of x] by simp
  have lower: "x - 1 < of_int (qcp_round_int m x)"
    using rounded floor_lower by (meson of_int_le_iff order_less_le_trans)
  have upper: "of_int (qcp_round_int m x) < x + 1"
    using rounded ceiling_upper by (meson of_int_le_iff order_le_less_trans)
  show ?thesis using lower upper by (simp add: abs_le_iff; linarith)
qed

lemma qcp_round_int_nearest_even_error:
  "\<bar>of_int (qcp_round_int mode_NE x) - x\<bar> \<le> (1 / 2 :: real)"
proof -
  let ?lo = "floor x"
  let ?hi = "ceiling x"
  have lo_le: "of_int ?lo \<le> x" by simp
  have hi_ge: "x \<le> of_int ?hi" by simp
  have span_int: "?hi - ?lo \<le> 1"
    by (rule ceiling_diff_floor_le_1)
  have span: "of_int ?hi - of_int ?lo \<le> (1::real)"
    using span_int by simp
  have floor_error:
    "x - of_int ?lo \<le> of_int ?hi - x \<Longrightarrow>
     \<bar>of_int ?lo - x\<bar> \<le> (1/2::real)"
    using lo_le hi_ge span by (simp add: abs_of_nonpos; linarith)
  have ceiling_error:
    "of_int ?hi - x \<le> x - of_int ?lo \<Longrightarrow>
     \<bar>of_int ?hi - x\<bar> \<le> (1/2::real)"
    using lo_le hi_ge span by (simp add: abs_of_nonneg; linarith)
  show ?thesis
  proof (cases "x - of_int ?lo < of_int ?hi - x")
    case True
    then show ?thesis
      unfolding qcp_round_int_def Let_def
      using floor_error by simp
  next
    case first: False
    show ?thesis
    proof (cases "of_int ?hi - x < x - of_int ?lo")
      case True
      then show ?thesis
        unfolding qcp_round_int_def Let_def
        using first ceiling_error by simp
    next
      case second: False
      have tie: "x - of_int ?lo = of_int ?hi - x"
        using first second by linarith
      show ?thesis
      proof (cases "even ?lo")
        case True
        then show ?thesis
          unfolding qcp_round_int_def Let_def
          using first second tie floor_error by simp
      next
        case False
        then show ?thesis
          unfolding qcp_round_int_def Let_def
          using first second tie ceiling_error by simp
      qed
    qed
  qed
qed

lemma qcp_scale2_less_iff:
  "qcp_scale2 a < qcp_scale2 b \<longleftrightarrow> a < b"
  by (simp add: qcp_scale2_powr)

lemma qcp_scale2_le_iff:
  "qcp_scale2 a \<le> qcp_scale2 b \<longleftrightarrow> a \<le> b"
  by (simp add: qcp_scale2_powr)

context
begin

declare qcp_scale2_less_iff[simp]
  qcp_scale2_le_iff[simp]

lemma qcp_binary_exponent_eqI:
  assumes nonzero: "y \<noteq> 0"
    and lower: "qcp_scale2 (k - 1) \<le> \<bar>y\<bar>"
    and upper: "\<bar>y\<bar> < qcp_scale2 k"
  shows "qcp_binary_exponent y = k"
proof -
  obtain current_lower current_upper where current:
      "qcp_scale2 (qcp_binary_exponent y - 1) \<le> \<bar>y\<bar>"
      "\<bar>y\<bar> < qcp_scale2 (qcp_binary_exponent y)"
    using qcp_binary_exponent_bounds[OF nonzero] by blast
  have not_less: "\<not> qcp_binary_exponent y < k"
  proof
    assume "qcp_binary_exponent y < k"
    then have "qcp_binary_exponent y \<le> k - 1" by simp
    then have "qcp_scale2 (qcp_binary_exponent y) \<le> qcp_scale2 (k - 1)"
      by simp
    with lower current(2) show False by linarith
  qed
  have not_greater: "\<not> k < qcp_binary_exponent y"
  proof
    assume "k < qcp_binary_exponent y"
    then have "k \<le> qcp_binary_exponent y - 1" by simp
    then have "qcp_scale2 k \<le>
        qcp_scale2 (qcp_binary_exponent y - 1)"
      by simp
    with upper current(1) show False by linarith
  qed
  show ?thesis using not_less not_greater by linarith
qed

lemma qcp_scale2_nat:
  "qcp_scale2 (int n) = of_nat (2 ^ n)"
  by (simp add: qcp_scale2_powr powr_realpow)

declare qcp_scale2_nat[simp]

lemma qcp_round_int_lower_int:
  assumes "of_int n \<le> x"
  shows "n \<le> qcp_round_int m x"
proof -
  have "n \<le> floor x" using assms by (simp add: le_floor_iff)
  moreover have "floor x \<le> qcp_round_int m x"
    using qcp_round_int_floor_ceiling by blast
  ultimately show ?thesis by linarith
qed

lemma qcp_round_int_upper_int:
  assumes "x \<le> of_int n"
  shows "qcp_round_int m x \<le> n"
proof -
  have "ceiling x \<le> n" using assms by (simp add: ceiling_le_iff)
  moreover have "qcp_round_int m x \<le> ceiling x"
    using qcp_round_int_floor_ceiling by blast
  ultimately show ?thesis by linarith
qed

lemma qcp_round_int_abs_lower:
  assumes nonnegative: "0 \<le> N"
    and lower: "of_int N \<le> \<bar>x\<bar>"
  shows "N \<le> \<bar>qcp_round_int m x\<bar>"
proof (cases "0 \<le> x")
  case True
  then have "of_int N \<le> x" using lower by simp
  then have "N \<le> qcp_round_int m x"
    by (rule qcp_round_int_lower_int)
  with nonnegative show ?thesis by linarith
next
  case False
  then have "x \<le> of_int (-N)" using lower by simp
  then have "qcp_round_int m x \<le> -N"
    by (rule qcp_round_int_upper_int)
  with nonnegative show ?thesis by linarith
qed

lemma qcp_round_int_abs_upper:
  assumes upper: "\<bar>x\<bar> < of_int N"
  shows "\<bar>qcp_round_int m x\<bar> \<le> N"
proof -
  have error: "\<bar>of_int (qcp_round_int m x) - x\<bar> \<le> (1::real)"
    by (rule qcp_round_int_error)
  have triangle:
    "\<bar>(of_int (qcp_round_int m x) :: real)\<bar> \<le>
       \<bar>of_int (qcp_round_int m x) - x\<bar> + \<bar>x\<bar>"
    using abs_triangle_ineq[of
      "of_int (qcp_round_int m x) - x" x] by simp
  have real_bound:
    "\<bar>(of_int (qcp_round_int m x) :: real)\<bar> < of_int N + 1"
  proof -
    have combined: "\<bar>of_int (qcp_round_int m x) - x\<bar> + \<bar>x\<bar>
        < 1 + of_int N"
      using add_le_less_mono[OF error upper] .
    have "\<bar>(of_int (qcp_round_int m x) :: real)\<bar> \<le>
        \<bar>of_int (qcp_round_int m x) - x\<bar> + \<bar>x\<bar>"
      by (rule triangle)
    also have "... < 1 + of_int N" by (rule combined)
    finally have final:
      "\<bar>(of_int (qcp_round_int m x) :: real)\<bar> < 1 + of_int N" .
    show ?thesis using final by (simp add: add.commute)
  qed
  have int_bound: "\<bar>qcp_round_int m x\<bar> < N + 1"
    using real_bound by simp
  show ?thesis using int_bound by linarith
qed

lemma qcp_cexp_subnormal_grid:
  fixes mantissa e emin :: int and precision :: nat
  assumes mantissa_nonzero: "mantissa \<noteq> 0"
    and exponent: "e = emin"
    and mantissa_upper:
      "\<bar>(of_int mantissa :: real)\<bar> < qcp_scale2 (int precision)"
  shows "qcp_cexp emin precision
      (of_int mantissa * qcp_scale2 e) = emin"
proof -
  let ?y = "(of_int mantissa :: real) * qcp_scale2 e"
  have scale_nonzero: "qcp_scale2 e \<noteq> 0"
    using qcp_scale2_pos[of e] by linarith
  have y_nonzero: "?y \<noteq> 0"
    using mantissa_nonzero scale_nonzero by simp
  have y_upper: "\<bar>?y\<bar> < qcp_scale2 (e + int precision)"
  proof -
    have "\<bar>?y\<bar> =
        \<bar>(of_int mantissa :: real)\<bar> * qcp_scale2 e"
      by (simp add: abs_mult abs_of_pos qcp_scale2_pos)
    also have "... < qcp_scale2 (int precision) * qcp_scale2 e"
      using mantissa_upper qcp_scale2_pos[of e]
      by (rule mult_strict_right_mono)
    also have "... = qcp_scale2 (e + int precision)"
      by (simp add: qcp_scale2_add mult.commute add.commute)
    finally show ?thesis .
  qed
  have exponent_upper:
    "qcp_binary_exponent ?y \<le> e + int precision"
  proof (rule ccontr)
    assume "\<not> qcp_binary_exponent ?y \<le> e + int precision"
    then have step:
      "e + int precision \<le> qcp_binary_exponent ?y - 1" by linarith
    have scale_step:
      "qcp_scale2 (e + int precision) \<le>
       qcp_scale2 (qcp_binary_exponent ?y - 1)"
      using step by simp
    have lower:
      "qcp_scale2 (qcp_binary_exponent ?y - 1) \<le> \<bar>?y\<bar>"
      using qcp_binary_exponent_bounds(1)[OF y_nonzero] .
    from y_upper scale_step lower show False by linarith
  qed
  have exponent_difference:
    "qcp_binary_exponent ?y - int precision \<le> emin"
    using exponent_upper exponent by linarith
  show ?thesis
    unfolding qcp_cexp_def qcp_FLT_exp_def exponent
    using exponent_difference exponent by simp
qed

lemma qcp_cexp_normal_grid:
  fixes mantissa e emin :: int and precision :: nat
  assumes mantissa_nonzero: "mantissa \<noteq> 0"
    and exponent_lower: "emin \<le> e"
    and mantissa_lower:
      "qcp_scale2 (int precision - 1) \<le>
       \<bar>(of_int mantissa :: real)\<bar>"
    and mantissa_upper:
      "\<bar>(of_int mantissa :: real)\<bar> < qcp_scale2 (int precision)"
  shows "qcp_cexp emin precision
      (of_int mantissa * qcp_scale2 e) = e"
proof -
  let ?y = "(of_int mantissa :: real) * qcp_scale2 e"
  have scale_nonzero: "qcp_scale2 e \<noteq> 0"
    using qcp_scale2_pos[of e] by linarith
  have y_nonzero: "?y \<noteq> 0"
    using mantissa_nonzero scale_nonzero by simp
  have abs_product:
    "\<bar>?y\<bar> = \<bar>(of_int mantissa :: real)\<bar> * qcp_scale2 e"
    by (simp add: abs_mult abs_of_pos qcp_scale2_pos)
  have y_lower:
    "qcp_scale2 (e + int precision - 1) \<le> \<bar>?y\<bar>"
  proof -
    have scale_nonnegative: "0 \<le> qcp_scale2 e"
      using qcp_scale2_pos[of e] by linarith
    have "qcp_scale2 (int precision - 1) * qcp_scale2 e
        \<le> \<bar>(of_int mantissa :: real)\<bar> * qcp_scale2 e"
      by (rule mult_right_mono[OF mantissa_lower scale_nonnegative])
    moreover have "qcp_scale2 (e + int precision - 1) =
        qcp_scale2 (int precision - 1) * qcp_scale2 e"
    proof -
      have "qcp_scale2 (e + int precision - 1) =
          qcp_scale2 ((int precision - 1) + e)"
        by (rule arg_cong[where f=qcp_scale2]) linarith
      also have "... = qcp_scale2 (int precision - 1) * qcp_scale2 e"
        by (rule qcp_scale2_add)
      finally show ?thesis .
    qed
    ultimately show ?thesis using abs_product by simp
  qed
  have y_upper: "\<bar>?y\<bar> < qcp_scale2 (e + int precision)"
  proof -
    have "\<bar>(of_int mantissa :: real)\<bar> * qcp_scale2 e
        < qcp_scale2 (int precision) * qcp_scale2 e"
      using mantissa_upper qcp_scale2_pos[of e]
      by (rule mult_strict_right_mono)
    then show ?thesis
      by (simp add: abs_product qcp_scale2_add add.commute)
  qed
  have binary:
    "qcp_binary_exponent ?y = e + int precision"
    by (rule qcp_binary_exponent_eqI[OF y_nonzero])
       (use y_lower y_upper in simp_all)
  show ?thesis
    unfolding qcp_cexp_def qcp_FLT_exp_def
    using binary exponent_lower by simp
qed

lemma qcp_scale2_diff:
  "qcp_scale2 (a - b) = qcp_scale2 a / qcp_scale2 b"
  by (simp add: qcp_scale2_powr powr_diff)

lemma qcp_normalized_input_normal_bounds:
  fixes emin :: int and precision :: nat and x :: real
  assumes nonzero: "x \<noteq> 0"
    and normal: "emin \<le> qcp_binary_exponent x - int precision"
  shows "qcp_scale2 (int precision - 1) \<le>
          \<bar>x / qcp_scale2 (qcp_cexp emin precision x)\<bar>"
    and "\<bar>x / qcp_scale2 (qcp_cexp emin precision x)\<bar> <
          qcp_scale2 (int precision)"
proof -
  let ?b = "qcp_binary_exponent x"
  let ?e = "qcp_cexp emin precision x"
  have e: "?e = ?b - int precision"
    unfolding qcp_cexp_def qcp_FLT_exp_def using normal by simp
  have scale_pos: "0 < qcp_scale2 ?e" by simp
  have scale_nonnegative: "0 \<le> qcp_scale2 ?e" using scale_pos by linarith
  have abs_div: "\<bar>x / qcp_scale2 ?e\<bar> = \<bar>x\<bar> / qcp_scale2 ?e"
    by (simp add: abs_divide abs_of_pos scale_pos)
  have lower_x: "qcp_scale2 (?b - 1) \<le> \<bar>x\<bar>"
    using qcp_binary_exponent_bounds(1)[OF nonzero] .
  have upper_x: "\<bar>x\<bar> < qcp_scale2 ?b"
    using qcp_binary_exponent_bounds(2)[OF nonzero] .
  have lower_div:
    "qcp_scale2 (?b - 1) / qcp_scale2 ?e \<le>
     \<bar>x\<bar> / qcp_scale2 ?e"
    by (rule divide_right_mono[OF lower_x scale_nonnegative])
  have upper_div:
    "\<bar>x\<bar> / qcp_scale2 ?e < qcp_scale2 ?b / qcp_scale2 ?e"
    using upper_x scale_pos by (rule divide_strict_right_mono)
  have lower_scale:
    "qcp_scale2 (?b - 1) / qcp_scale2 ?e =
     qcp_scale2 (int precision - 1)"
  proof -
    have quotient:
      "qcp_scale2 (?b - 1) / qcp_scale2 ?e =
       qcp_scale2 ((?b - 1) - ?e)"
      using qcp_scale2_diff[of "?b - 1" ?e] by simp
    have index: "(?b - 1) - ?e = int precision - 1"
      using e by linarith
    show ?thesis using quotient index by simp
  qed
  have upper_scale:
    "qcp_scale2 ?b / qcp_scale2 ?e = qcp_scale2 (int precision)"
  proof -
    have quotient:
      "qcp_scale2 ?b / qcp_scale2 ?e = qcp_scale2 (?b - ?e)"
      using qcp_scale2_diff[of ?b ?e] by simp
    have index: "?b - ?e = int precision" using e by linarith
    show ?thesis using quotient index by simp
  qed
  show "qcp_scale2 (int precision - 1) \<le> \<bar>x / qcp_scale2 ?e\<bar>"
    using lower_div by (simp only: lower_scale abs_div)
  show "\<bar>x / qcp_scale2 ?e\<bar> < qcp_scale2 (int precision)"
    using upper_div by (simp only: upper_scale abs_div)
qed

lemma qcp_normalized_input_subnormal_upper:
  fixes emin :: int and precision :: nat and x :: real
  assumes nonzero: "x \<noteq> 0"
    and subnormal: "qcp_binary_exponent x - int precision < emin"
  shows "\<bar>x / qcp_scale2 (qcp_cexp emin precision x)\<bar> <
          qcp_scale2 (int precision)"
proof -
  let ?b = "qcp_binary_exponent x"
  let ?e = "qcp_cexp emin precision x"
  have e: "?e = emin"
    unfolding qcp_cexp_def qcp_FLT_exp_def using subnormal by simp
  have exponent_lt: "?b - emin < int precision" using subnormal by linarith
  have scale_exponent_lt:
    "qcp_scale2 (?b - emin) < qcp_scale2 (int precision)"
    by (rule qcp_scale2_less_iff[THEN iffD2]) (rule exponent_lt)
  have scale_pos: "0 < qcp_scale2 ?e" by simp
  have abs_div: "\<bar>x / qcp_scale2 ?e\<bar> = \<bar>x\<bar> / qcp_scale2 ?e"
    by (simp add: abs_divide abs_of_pos scale_pos)
  have upper_x: "\<bar>x\<bar> < qcp_scale2 ?b"
    using qcp_binary_exponent_bounds(2)[OF nonzero] .
  have upper_div:
    "\<bar>x\<bar> / qcp_scale2 ?e < qcp_scale2 ?b / qcp_scale2 ?e"
    using upper_x scale_pos by (rule divide_strict_right_mono)
  have upper_scale:
    "qcp_scale2 ?b / qcp_scale2 ?e = qcp_scale2 (?b - emin)"
  proof -
    have "qcp_scale2 ?b / qcp_scale2 ?e = qcp_scale2 (?b - ?e)"
      using qcp_scale2_diff[of ?b ?e] by simp
    then show ?thesis using e by simp
  qed
  have "\<bar>x / qcp_scale2 ?e\<bar> < qcp_scale2 (?b - emin)"
    using upper_div by (simp only: abs_div upper_scale)
  with scale_exponent_lt show ?thesis by linarith
qed

lemma qcp_generic_format_gridI:
  fixes emin e mantissa :: int and precision :: nat
  assumes exponent:
    "qcp_cexp emin precision (of_int mantissa * qcp_scale2 e) = e"
  shows "qcp_generic_format emin precision
      (of_int mantissa * qcp_scale2 e)"
  unfolding qcp_generic_format_def
  apply (rule exI[of _ mantissa])
  using exponent by simp

lemma qcp_cexp_normal_grid_shift:
  fixes h e emin :: int and p :: nat
  assumes "h \<noteq> 0" "emin \<le> e + 1"
    "qcp_scale2 (int p - 1) \<le> \<bar>(of_int h :: real)\<bar>"
    "\<bar>(of_int h :: real)\<bar> < qcp_scale2 (int p)"
  shows "qcp_cexp emin p (of_int h * qcp_scale2 (e + 1)) = e + 1"
  using assms
  by (rule qcp_cexp_normal_grid[where mantissa=h and e="e + 1"])

lemma qcp_positive_half_exponent:
  fixes emin e :: int and q :: nat
  assumes "emin \<le> e"
  shows "qcp_cexp emin (Suc q)
      (of_int ((2::int)^q) * qcp_scale2 (e + 1)) = e + 1"
proof (rule qcp_cexp_normal_grid_shift)
  show "(2::int)^q \<noteq> 0" by simp
  show "emin \<le> e + 1" using assms by linarith
  show "qcp_scale2 (int (Suc q) - 1) \<le>
      \<bar>(of_int ((2::int)^q) :: real)\<bar>" by simp
  show "\<bar>(of_int ((2::int)^q) :: real)\<bar> <
      qcp_scale2 (int (Suc q))"
    by (simp only: qcp_scale2_nat) simp
qed

lemma qcp_negative_half_exponent:
  fixes emin e :: int and q :: nat
  assumes "emin \<le> e"
  shows "qcp_cexp emin (Suc q)
      (of_int (- ((2::int)^q)) * qcp_scale2 (e + 1)) = e + 1"
proof (rule qcp_cexp_normal_grid_shift)
  show "- ((2::int)^q) \<noteq> 0" by simp
  show "emin \<le> e + 1" using assms by linarith
  show "qcp_scale2 (int (Suc q) - 1) \<le>
      \<bar>(of_int (- ((2::int)^q)) :: real)\<bar>" by simp
  show "\<bar>(of_int (- ((2::int)^q)) :: real)\<bar> <
      qcp_scale2 (int (Suc q))"
    by (simp only: qcp_scale2_nat) simp
qed

lemma qcp_generic_format_carry:
  fixes emin e mantissa :: int and q :: nat
  assumes exponent_lower: "emin \<le> e"
    and carry: "\<bar>mantissa\<bar> = (2::int) ^ Suc q"
  shows "qcp_generic_format emin (Suc q)
      (of_int mantissa * qcp_scale2 e)"
proof -
  show ?thesis
  proof (cases "0 \<le> mantissa")
  case True
  have mantissa: "mantissa = (2::int) ^ Suc q"
    using carry True by simp
  have half_exponent:
    "qcp_cexp emin (Suc q)
      (of_int ((2::int)^q) * qcp_scale2 (e + 1)) = e + 1"
    by (rule qcp_positive_half_exponent, rule exponent_lower)
  have value_eq:
    "(of_int mantissa :: real) * qcp_scale2 e =
     of_int ((2::int)^q) * qcp_scale2 (e + 1)"
    unfolding mantissa qcp_scale2_succ
    by (simp add: power_Suc mult.assoc mult.commute mult.left_commute)
  show ?thesis
    unfolding qcp_generic_format_def value_eq half_exponent
    by blast
next
  case False
  have mantissa: "mantissa = - ((2::int) ^ Suc q)"
    using carry False by (simp add: abs_of_neg)
  have half_exponent:
    "qcp_cexp emin (Suc q)
      (of_int (- ((2::int)^q)) * qcp_scale2 (e + 1)) = e + 1"
    by (rule qcp_negative_half_exponent, rule exponent_lower)
  have value_eq:
    "(of_int mantissa :: real) * qcp_scale2 e =
     of_int (- ((2::int)^q)) * qcp_scale2 (e + 1)"
    unfolding mantissa qcp_scale2_succ
    by (simp add: power_Suc mult.assoc mult.commute mult.left_commute)
  show ?thesis
    unfolding qcp_generic_format_def value_eq half_exponent
    by blast
  qed
qed

lemma qcp_flt_round_generic:
  assumes precision_positive: "0 < precision"
  shows "qcp_generic_format emin precision
      (qcp_flt_round emin precision mode x)"
proof -
  obtain q where precision: "precision = Suc q"
    using precision_positive by (cases precision) auto
  let ?e = "qcp_cexp emin precision x"
  let ?u = "x / qcp_scale2 ?e"
  let ?mantissa = "qcp_round_int mode ?u"
  let ?rounded = "(of_int ?mantissa :: real) * qcp_scale2 ?e"
  have rounded: "qcp_flt_round emin precision mode x = ?rounded"
    by (simp add: qcp_flt_round_def Let_def)
  have exponent_lower: "emin \<le> ?e"
    unfolding qcp_cexp_def qcp_FLT_exp_def by simp
  show ?thesis
  proof (cases "x = 0")
    case True
    have round_int_zero: "qcp_round_int mode (0::real) = 0"
      using qcp_round_int_exact[of mode 0] by simp
    have round_zero: "qcp_flt_round emin precision mode x = 0"
      using True round_int_zero by (simp add: qcp_flt_round_def Let_def)
    show ?thesis
      unfolding round_zero qcp_generic_format_def
      by (rule exI[of _ 0]) simp
  next
    case x_nonzero: False
    show ?thesis
    proof (cases "emin \<le> qcp_binary_exponent x - int precision")
      case normal: True
      have input_lower:
        "of_int ((2::int)^q) \<le> \<bar>?u\<bar>"
        using qcp_normalized_input_normal_bounds(1)
          [OF x_nonzero normal]
        unfolding precision
        by simp
      have input_upper:
        "\<bar>?u\<bar> < of_int ((2::int)^precision)"
        using qcp_normalized_input_normal_bounds(2)
          [OF x_nonzero normal]
        by (simp add: qcp_scale2_nat)
      have mantissa_lower:
        "(2::int)^q \<le> \<bar>?mantissa\<bar>"
        by (rule qcp_round_int_abs_lower[OF _ input_lower]) simp
      have mantissa_upper:
        "\<bar>?mantissa\<bar> \<le> (2::int)^precision"
        by (rule qcp_round_int_abs_upper[OF input_upper])
      show ?thesis
      proof (cases "\<bar>?mantissa\<bar> = (2::int)^precision")
        case True
        have generic: "qcp_generic_format emin precision ?rounded"
          unfolding precision
          apply (rule qcp_generic_format_carry[
              where e="qcp_cexp emin (Suc q) x"
                and mantissa="qcp_round_int mode
                  (x / qcp_scale2 (qcp_cexp emin (Suc q) x))"
                and q=q])
          subgoal using exponent_lower precision by simp
          subgoal using True precision by simp
          done
        show ?thesis using generic rounded by simp
      next
        case no_carry: False
        have mantissa_upper_strict:
          "\<bar>(of_int ?mantissa :: real)\<bar> <
           qcp_scale2 (int precision)"
        proof -
          have int_strict: "\<bar>?mantissa\<bar> < (2::int)^precision"
            using mantissa_upper no_carry by linarith
          have cast:
            "(of_int \<bar>?mantissa\<bar> :: real) <
             of_int ((2::int)^precision)"
            by (rule of_int_less_iff[THEN iffD2, OF int_strict])
          have abs_cast:
            "\<bar>(of_int ?mantissa :: real)\<bar> =
             of_int \<bar>?mantissa\<bar>" by simp
          have scale_cast:
            "(of_int ((2::int)^precision) :: real) =
             qcp_scale2 (int precision)"
            by (simp add: qcp_scale2_nat)
          show ?thesis using cast abs_cast scale_cast by linarith
        qed
        have mantissa_nonzero: "?mantissa \<noteq> 0"
          using mantissa_lower by auto
        have mantissa_lower_real:
          "qcp_scale2 (int precision - 1) \<le>
           \<bar>(of_int ?mantissa :: real)\<bar>"
        proof -
          have cast:
            "(of_int ((2::int)^q) :: real) \<le>
             of_int \<bar>?mantissa\<bar>"
            by (rule of_int_le_iff[THEN iffD2, OF mantissa_lower])
          have scale_cast:
            "qcp_scale2 (int precision - 1) =
             (of_int ((2::int)^q) :: real)"
            unfolding precision by simp
          have abs_cast:
            "\<bar>(of_int ?mantissa :: real)\<bar> =
             of_int \<bar>?mantissa\<bar>" by simp
          show ?thesis using cast scale_cast abs_cast by linarith
        qed
        have exponent:
          "qcp_cexp emin precision ?rounded = ?e"
          by (rule qcp_cexp_normal_grid)
             (use mantissa_nonzero exponent_lower mantissa_lower_real
               mantissa_upper_strict in auto)
        have generic: "qcp_generic_format emin precision ?rounded"
          by (rule qcp_generic_format_gridI[OF exponent])
        show ?thesis using generic rounded by simp
      qed
    next
      case subnormal: False
      have subnormal_strict:
        "qcp_binary_exponent x - int precision < emin"
        using subnormal by linarith
      have exponent: "?e = emin"
        unfolding qcp_cexp_def qcp_FLT_exp_def
        using subnormal_strict by simp
      have input_upper:
        "\<bar>?u\<bar> < of_int ((2::int)^precision)"
        using qcp_normalized_input_subnormal_upper
          [OF x_nonzero subnormal_strict]
        by (simp add: qcp_scale2_nat)
      have mantissa_upper:
        "\<bar>?mantissa\<bar> \<le> (2::int)^precision"
        by (rule qcp_round_int_abs_upper[OF input_upper])
      show ?thesis
      proof (cases "?mantissa = 0")
        case True
        have rounded_zero: "?rounded = 0"
          using True by simp
        have generic: "qcp_generic_format emin precision ?rounded"
          unfolding rounded_zero qcp_generic_format_def
          by (rule exI[of _ 0]) simp
        show ?thesis using generic rounded by simp
      next
        case mantissa_nonzero: False
        show ?thesis
        proof (cases "\<bar>?mantissa\<bar> = (2::int)^precision")
          case True
          have generic: "qcp_generic_format emin precision ?rounded"
            unfolding precision
            apply (rule qcp_generic_format_carry[
                where e="qcp_cexp emin (Suc q) x"
                  and mantissa="qcp_round_int mode
                    (x / qcp_scale2 (qcp_cexp emin (Suc q) x))"
                  and q=q])
            subgoal using exponent_lower precision by simp
            subgoal using True precision by simp
            done
          show ?thesis using generic rounded by simp
        next
          case no_carry: False
          have mantissa_upper_strict:
            "\<bar>(of_int ?mantissa :: real)\<bar> <
             qcp_scale2 (int precision)"
          proof -
            have int_strict: "\<bar>?mantissa\<bar> < (2::int)^precision"
              using mantissa_upper no_carry by linarith
            have cast:
              "(of_int \<bar>?mantissa\<bar> :: real) <
               of_int ((2::int)^precision)"
              by (rule of_int_less_iff[THEN iffD2, OF int_strict])
            have abs_cast:
              "\<bar>(of_int ?mantissa :: real)\<bar> =
               of_int \<bar>?mantissa\<bar>" by simp
            have scale_cast:
              "(of_int ((2::int)^precision) :: real) =
               qcp_scale2 (int precision)"
              by (simp add: qcp_scale2_nat)
            show ?thesis using cast abs_cast scale_cast by linarith
          qed
          have result_exponent:
            "qcp_cexp emin precision ?rounded = emin"
            by (rule qcp_cexp_subnormal_grid)
               (use mantissa_nonzero exponent mantissa_upper_strict in auto)
          have result_exponent':
            "qcp_cexp emin precision ?rounded = ?e"
            using result_exponent exponent by simp
          have generic: "qcp_generic_format emin precision ?rounded"
            by (rule qcp_generic_format_gridI[OF result_exponent'])
          show ?thesis using generic rounded by simp
        qed
      qed
    qed
  qed
qed

end

section \<open>Constructive IEEE nearest-even encoding\<close>


lemma qcp_flt_round_float_value:
  "real_of_float (qcp_flt_round_float emin precision mode x) =
   qcp_flt_round emin precision mode x"
  unfolding qcp_flt_round_float_def qcp_flt_round_def
  by (simp add: Let_def qcp_scale2_powr)

lemma qcp_finite_Float_from_raw_bounds:
  fixes m e top :: int and precision :: nat
  defines "f \<equiv> Float m e"
  assumes precision: "precision = Suc LENGTH('f)"
    and lower: "1 - 2 ^ (LENGTH('e) - 1) - int LENGTH('f) < e"
    and upper: "e \<le> top"
    and top_equation:
      "top + int precision = 2 ^ (LENGTH('e) - 1)"
    and mantissa: "\<bar>m\<bar> \<le> (2::int)^precision"
    and carry: "\<bar>m\<bar> = (2::int)^precision \<Longrightarrow> e < top"
  shows "Conversion_IEEE_Float.is_finite_Float
    TYPE(('e::len, 'f::len) IEEE.float) f"
proof (cases "m = 0")
  case True
  have f_zero: "f = 0"
    unfolding f_def real_of_float_eq using True by simp
  show ?thesis
    unfolding Conversion_IEEE_Float.is_finite_Float_def
    using f_zero by simp
next
  case m_nonzero: False
  show ?thesis
  proof (cases "\<bar>m\<bar> = (2::int)^precision")
    case no_carry: False
    have m_strict: "\<bar>m\<bar> < (2::int)^precision"
      using mantissa no_carry by linarith
    have f_nonzero: "f \<noteq> 0"
      unfolding f_def real_of_float_eq using m_nonzero by simp
    obtain i :: nat where shift:
        "m = Float.mantissa f * 2 ^ i"
        "e = Float.exponent f - int i"
      by (rule denormalize_shift[
          OF f_def[THEN meta_eq_to_obj_eq] f_nonzero])
    have power_positive: "(0::int) < 2 ^ i" by simp
    have power_at_least_one: "(1::int) \<le> 2 ^ i" by simp
    have abs_product:
      "\<bar>m\<bar> = \<bar>Float.mantissa f\<bar> * 2 ^ i"
      using shift(1) by (simp add: abs_mult)
    have canonical_abs_le: "\<bar>Float.mantissa f\<bar> \<le> \<bar>m\<bar>"
    proof -
      have "\<bar>Float.mantissa f\<bar> * 1 \<le>
          \<bar>Float.mantissa f\<bar> * 2 ^ i"
        by (rule mult_left_mono[OF power_at_least_one]) simp
      then show ?thesis using abs_product by simp
    qed
    have canonical_strict:
      "\<bar>Float.mantissa f\<bar> < (2::int)^precision"
      using canonical_abs_le m_strict by linarith
    have bitlen_bound: "bitlen \<bar>Float.mantissa f\<bar> \<le> int precision"
      using canonical_strict
      by (simp add: bitlen_le_iff_power)
    have exponent_lower:
      "1 - 2 ^ (LENGTH('e) - 1) - int LENGTH('f) <
       Float.exponent f"
      using lower shift(2) by linarith
    have sum_identity:
      "bitlen \<bar>Float.mantissa f\<bar> + Float.exponent f =
       bitlen \<bar>m\<bar> + e"
      using bitlen_Float[of m e] m_nonzero unfolding f_def by simp
    have raw_bitlen: "bitlen \<bar>m\<bar> \<le> int precision"
      using m_strict by (simp add: bitlen_le_iff_power)
    have sum_upper:
      "bitlen \<bar>Float.mantissa f\<bar> + Float.exponent f \<le>
       2 ^ (LENGTH('e) - 1)"
      using sum_identity raw_bitlen upper top_equation by linarith
    then show ?thesis
      unfolding Conversion_IEEE_Float.is_finite_Float_eq Let_def
      using bitlen_bound exponent_lower sum_upper precision
      by linarith
  next
    case is_carry: True
    have m_cases:
      "m = (2::int)^precision \<or> m = - ((2::int)^precision)"
      using is_carry by linarith
    have carry_upper: "e + int precision <
        2 ^ (LENGTH('e) - 1)"
      using carry[OF is_carry] top_equation by linarith
    have carry_lower:
      "1 - 2 ^ (LENGTH('e) - 1) - int LENGTH('f) <
       e + int precision"
      using lower by linarith
    consider (positive) "m = (2::int)^precision"
      | (negative) "m = - ((2::int)^precision)"
      using m_cases by blast
    then show ?thesis
    proof cases
      case positive
      have f_eq: "f = Float 1 (e + int precision)"
        unfolding f_def real_of_float_eq
        using positive by (simp add: powr_add powr_realpow)
      have mantissa_one:
        "Float.mantissa (Float 1 (e + int precision)) = 1"
        by (subst Float.compute_mantissa) simp
      have exponent_one:
        "Float.exponent (Float 1 (e + int precision)) =
         e + int precision"
        by (subst Float.compute_exponent) simp
      have bitlen_one: "bitlen (1::int) = 1"
        by (simp add: bitlen_alt_def)
      have bitlen_mantissa_one:
        "bitlen \<bar>Float.mantissa
          (Float 1 (e + int precision))\<bar> = 1"
        using mantissa_one bitlen_one by simp
      show ?thesis
        unfolding f_eq Conversion_IEEE_Float.is_finite_Float_eq Let_def
        apply (simp only: bitlen_mantissa_one exponent_one)
        apply (intro conjI)
        subgoal by simp
        subgoal using carry_upper top_equation by linarith
        subgoal using carry_lower by linarith
        done
    next
      case negative
      have f_eq: "f = Float (-1) (e + int precision)"
        unfolding f_def real_of_float_eq
        using negative by (simp add: powr_add powr_realpow)
      have mantissa_minus_one:
        "Float.mantissa (Float (-1) (e + int precision)) = -1"
        by (subst Float.compute_mantissa) simp
      have exponent_minus_one:
        "Float.exponent (Float (-1) (e + int precision)) =
         e + int precision"
        by (subst Float.compute_exponent) simp
      have bitlen_one: "bitlen (1::int) = 1"
        by (simp add: bitlen_alt_def)
      have bitlen_mantissa_minus_one:
        "bitlen \<bar>Float.mantissa
          (Float (-1) (e + int precision))\<bar> = 1"
        using mantissa_minus_one bitlen_one by simp
      show ?thesis
        unfolding f_eq Conversion_IEEE_Float.is_finite_Float_eq Let_def
        apply (simp only: bitlen_mantissa_minus_one exponent_minus_one)
        apply (intro conjI)
        subgoal by simp
        subgoal using carry_upper top_equation by linarith
        subgoal using carry_lower by linarith
        done
    qed
  qed
qed

lemma qcp_round_mantissa_upper:
  assumes precision_positive: "0 < precision"
  shows "\<bar>qcp_round_int mode
      (x / qcp_scale2 (qcp_cexp emin precision x))\<bar>
      \<le> (2::int)^precision"
proof (cases "x = 0")
  case True
  have round_zero: "qcp_round_int mode (0::real) = 0"
    using qcp_round_int_exact[of mode 0] by simp
  show ?thesis using True round_zero by simp
next
  case x_nonzero: False
  show ?thesis
  proof (cases "emin \<le> qcp_binary_exponent x - int precision")
    case True
    have input_upper:
      "\<bar>x / qcp_scale2 (qcp_cexp emin precision x)\<bar> <
       of_int ((2::int)^precision)"
      using qcp_normalized_input_normal_bounds(2)[OF x_nonzero True]
      by (simp add: qcp_scale2_nat)
    show ?thesis
      by (rule qcp_round_int_abs_upper[OF input_upper])
  next
    case False
    have strict:
      "qcp_binary_exponent x - int precision < emin"
      using False by linarith
    have input_upper:
      "\<bar>x / qcp_scale2 (qcp_cexp emin precision x)\<bar> <
       of_int ((2::int)^precision)"
      using qcp_normalized_input_subnormal_upper[OF x_nonzero strict]
      by (simp add: qcp_scale2_nat)
    show ?thesis
      by (rule qcp_round_int_abs_upper[OF input_upper])
  qed
qed

lemma qcp_cexp_upper_from_grid:
  fixes emin top :: int
  assumes emin_top: "emin \<le> top"
    and zero_top: "- int precision \<le> top"
    and inside:
      "\<bar>x\<bar> <
       (of_int ((2::int)^precision) - (1/2::real)) * qcp_scale2 top"
  shows "qcp_cexp emin precision x \<le> top"
proof (cases "x = 0")
  case True
  then show ?thesis
    unfolding qcp_cexp_def qcp_FLT_exp_def qcp_binary_exponent_def
    using emin_top zero_top by simp
next
  case x_nonzero: False
  have factor_upper:
    "of_int ((2::int)^precision) - (1/2::real) <
     qcp_scale2 (int precision)"
    by (simp add: qcp_scale2_nat)
  have scale_positive: "0 < qcp_scale2 top" by simp
  have x_upper:
    "\<bar>x\<bar> < qcp_scale2 (top + int precision)"
  proof -
    have "\<bar>x\<bar> <
        qcp_scale2 (int precision) * qcp_scale2 top"
      using inside mult_strict_right_mono[OF factor_upper scale_positive]
      by linarith
    then show ?thesis
      by (simp add: qcp_scale2_add mult.commute)
  qed
  have binary_upper:
    "qcp_binary_exponent x \<le> top + int precision"
  proof (rule ccontr)
    assume "\<not> qcp_binary_exponent x \<le> top + int precision"
    then have "top + int precision \<le> qcp_binary_exponent x - 1"
      by linarith
    then have scale_order:
      "qcp_scale2 (top + int precision) \<le>
       qcp_scale2 (qcp_binary_exponent x - 1)"
      using qcp_scale2_le_iff[THEN iffD2] by blast
    have lower:
      "qcp_scale2 (qcp_binary_exponent x - 1) \<le> \<bar>x\<bar>"
      using qcp_binary_exponent_bounds(1)[OF x_nonzero] .
    from x_upper scale_order lower show False by linarith
  qed
  show ?thesis
    unfolding qcp_cexp_def qcp_FLT_exp_def
    using binary_upper emin_top by simp
qed

lemma qcp_nearest_carry_below_top:
  fixes emin top :: int
  assumes inside:
      "\<bar>x\<bar> <
       (of_int ((2::int)^precision) - (1/2::real)) * qcp_scale2 top"
    and exponent:
      "qcp_cexp emin precision x \<le> top"
    and carry:
      "\<bar>qcp_round_int mode_NE
        (x / qcp_scale2 (qcp_cexp emin precision x))\<bar> =
       (2::int)^precision"
  shows "qcp_cexp emin precision x < top"
proof (rule ccontr)
  assume "\<not> qcp_cexp emin precision x < top"
  with exponent have exponent_eq:
    "qcp_cexp emin precision x = top" by linarith
  let ?u = "x / qcp_scale2 top"
  have scale_positive: "0 < qcp_scale2 top" by simp
  have input_upper:
    "\<bar>?u\<bar> < of_int ((2::int)^precision) - (1/2::real)"
  proof -
    have abs_div:
      "\<bar>x / qcp_scale2 top\<bar> = \<bar>x\<bar> / qcp_scale2 top"
      by (simp add: abs_divide abs_of_pos scale_positive)
    have divided:
      "\<bar>x\<bar> / qcp_scale2 top <
       ((of_int ((2::int)^precision) - (1/2::real)) *
          qcp_scale2 top) / qcp_scale2 top"
      by (rule divide_strict_right_mono[OF inside scale_positive])
    show ?thesis
      using divided scale_positive
      unfolding abs_div by simp
  qed
  have error:
    "\<bar>of_int (qcp_round_int mode_NE ?u) - ?u\<bar> \<le> (1/2::real)"
    by (rule qcp_round_int_nearest_even_error)
  have triangle:
    "\<bar>(of_int (qcp_round_int mode_NE ?u) :: real)\<bar> \<le>
     \<bar>of_int (qcp_round_int mode_NE ?u) - ?u\<bar> + \<bar>?u\<bar>"
    using abs_triangle_ineq[of
      "of_int (qcp_round_int mode_NE ?u) - ?u" ?u] by simp
  have rounded_upper:
    "\<bar>(of_int (qcp_round_int mode_NE ?u) :: real)\<bar> <
     of_int ((2::int)^precision)"
    using triangle error input_upper by linarith
  have carry_real:
    "\<bar>(of_int (qcp_round_int mode_NE ?u) :: real)\<bar> =
     of_int ((2::int)^precision)"
  proof -
    have carry_int:
      "\<bar>qcp_round_int mode_NE ?u\<bar> = (2::int)^precision"
      using carry unfolding exponent_eq by simp
    have cast:
      "(of_int \<bar>qcp_round_int mode_NE ?u\<bar> :: real) =
       of_int ((2::int)^precision)"
      using carry_int by simp
    show ?thesis using cast by simp
  qed
  from rounded_upper carry_real show False by simp
qed

lemma qcp_nearest_round_float_finite_grid:
  fixes emin top :: int
  assumes exponent_width: "1 < LENGTH('e)"
    and precision: "precision = Suc LENGTH('f)"
    and emin:
      "emin = 1 - int (IEEE.bias TYPE(('e::len, 'f::len) IEEE.float)) -
        int LENGTH('f)"
    and top:
      "top = int (IEEE.bias TYPE(('e, 'f) IEEE.float)) - int LENGTH('f)"
    and inside:
      "\<bar>x\<bar> <
       (of_int ((2::int)^precision) - (1/2::real)) * qcp_scale2 top"
  shows "Conversion_IEEE_Float.is_finite_Float
    TYPE(('e, 'f) IEEE.float)
    (qcp_flt_round_float emin precision mode_NE x)"
proof -
  let ?e = "qcp_cexp emin precision x"
  let ?m = "qcp_round_int mode_NE (x / qcp_scale2 ?e)"
  have precision_positive: "0 < precision"
    using precision by simp
  have bias_positive:
    "0 < int (IEEE.bias TYPE(('e, 'f) IEEE.float))"
    unfolding IEEE.bias_def
    using exponent_width
    by (simp add: of_nat_diff one_less_power)
  have emin_top: "emin \<le> top"
    unfolding emin top
    using bias_positive by linarith
  have zero_top: "- int precision \<le> top"
    unfolding top IEEE.bias_def using precision by simp
  have exponent_upper: "?e \<le> top"
    by (rule qcp_cexp_upper_from_grid[
        OF emin_top zero_top inside])
  have exponent_lower: "emin \<le> ?e"
    unfolding qcp_cexp_def qcp_FLT_exp_def by simp
  have mantissa_upper: "\<bar>?m\<bar> \<le> (2::int)^precision"
    by (rule qcp_round_mantissa_upper[OF precision_positive])
  have carry:
    "\<bar>?m\<bar> = (2::int)^precision \<Longrightarrow> ?e < top"
    using qcp_nearest_carry_below_top[
      OF inside exponent_upper] by simp
  have lower_equation:
    "1 - 2 ^ (LENGTH('e) - 1) - int LENGTH('f) < ?e"
    using exponent_lower unfolding emin IEEE.bias_def
    by (simp add: of_nat_diff)
  have top_equation:
    "top + int precision = 2 ^ (LENGTH('e) - 1)"
    unfolding top IEEE.bias_def using precision
    by (simp add: of_nat_diff)
  show ?thesis
    unfolding qcp_flt_round_float_def Let_def
    apply (rule qcp_finite_Float_from_raw_bounds[
        where top=top and precision=precision])
    subgoal by (rule precision)
    subgoal by (rule lower_equation)
    subgoal by (rule exponent_upper)
    subgoal by (rule top_equation)
    subgoal by (rule mantissa_upper)
    subgoal by (rule carry)
    done
qed

lemma qcp_emax_minus_one_twice_bias:
  assumes "1 < LENGTH('e)"
  shows "IEEE.emax TYPE(('e::len, 'f::len) IEEE.float) - 1 =
    2 * IEEE.bias TYPE(('e, 'f) IEEE.float)"
proof -
  obtain n where length: "LENGTH('e) = Suc n"
    using len_gt_0[where 'a='e] by (cases "LENGTH('e)") auto
  have n_positive: "0 < n" using assms length by simp
  show ?thesis
    unfolding IEEE.emax_def IEEE.bias_def
    using n_positive
    by (simp add: unat_minus_one_word length power_Suc)
qed

lemma qcp_threshold_grid:
  fixes precision :: nat and top :: int
  assumes exponent_width: "1 < LENGTH('e)"
    and precision: "precision = Suc LENGTH('f)"
    and top:
      "top = int (IEEE.bias TYPE(('e::len, 'f::len) IEEE.float)) -
        int LENGTH('f)"
    and fraction_bias:
      "LENGTH('f) \<le> IEEE.bias TYPE(('e, 'f) IEEE.float)"
  shows "IEEE.threshold TYPE(('e, 'f) IEEE.float) =
    (of_int ((2::int)^precision) - (1/2::real)) * qcp_scale2 top"
proof -
  let ?b = "IEEE.bias TYPE(('e, 'f) IEEE.float)"
  let ?w = "LENGTH('f)"
  have emax: "IEEE.emax TYPE(('e, 'f) IEEE.float) - 1 = 2 * ?b"
    by (rule qcp_emax_minus_one_twice_bias[OF exponent_width])
  have top_nonnegative: "0 \<le> top"
    unfolding top using fraction_bias by simp
  have scale:
    "qcp_scale2 top = (2::real) ^ (?b - ?w)"
    unfolding qcp_scale2_def using top_nonnegative top by simp
  have bias_power:
    "(2::real) ^ (2 * ?b) / 2 ^ ?b = 2 ^ ?b"
    unfolding mult_2
    by (simp add: power_add)
  have fraction_power:
    "(2::real) ^ Suc ?w = 2 * 2 ^ ?w"
    by (simp add: power_Suc)
  have split_bias:
    "(2::real)^?b = 2^?w * 2^(?b - ?w)"
    using fraction_bias
    by (metis add.commute le_add_diff_inverse power_add)
  show ?thesis
    unfolding IEEE.threshold_def emax scale precision
    using bias_power fraction_power split_bias
    by (simp add: field_simps)
qed

lemma qcp_round_nearest_even_payload_finite:
  assumes exponent_width: "1 < LENGTH('e)"
    and fraction_bias:
      "LENGTH('f) \<le> IEEE.bias TYPE(('e::len, 'f::len) IEEE.float)"
    and inside:
      "\<bar>x\<bar> < IEEE.threshold TYPE(('e, 'f) IEEE.float)"
  shows "Conversion_IEEE_Float.is_finite_Float
    TYPE(('e, 'f) IEEE.float)
    (qcp_flt_round_float
      (qcp_ieee_emin TYPE(('e, 'f) IEEE.float))
      (qcp_ieee_precision TYPE(('e, 'f) IEEE.float))
      mode_NE x)"
proof -
  let ?precision = "qcp_ieee_precision TYPE(('e, 'f) IEEE.float)"
  let ?top = "int (IEEE.bias TYPE(('e, 'f) IEEE.float)) - int LENGTH('f)"
  have threshold:
    "IEEE.threshold TYPE(('e, 'f) IEEE.float) =
     (of_int ((2::int)^?precision) - (1/2::real)) * qcp_scale2 ?top"
    by (rule qcp_threshold_grid)
       (use exponent_width fraction_bias in
         \<open>simp_all add: qcp_ieee_precision_def\<close>)
  have inside_grid:
    "\<bar>x\<bar> <
     (of_int ((2::int)^?precision) - (1/2::real)) * qcp_scale2 ?top"
    using inside unfolding threshold .
  show ?thesis
    apply (rule qcp_nearest_round_float_finite_grid[
        where top="int (IEEE.bias TYPE(('e, 'f) IEEE.float)) -
          int LENGTH('f)"])
    subgoal by (rule exponent_width)
    subgoal by (simp add: qcp_ieee_precision_def)
    subgoal by (simp add: qcp_ieee_emin_def)
    subgoal by simp
    subgoal by (rule inside_grid)
    done
qed

lemma qcp_round_nearest_even_value:
  assumes exponent_width: "1 < LENGTH('e)"
    and fraction_bias:
      "LENGTH('f) \<le> IEEE.bias TYPE(('e::len, 'f::len) IEEE.float)"
    and inside:
      "\<bar>x\<bar> < IEEE.threshold TYPE(('e, 'f) IEEE.float)"
  shows "IEEE.valof
      (qcp_round_nearest_even x :: ('e, 'f) IEEE.float) =
    qcp_flt_round
      (qcp_ieee_emin TYPE(('e, 'f) IEEE.float))
      (qcp_ieee_precision TYPE(('e, 'f) IEEE.float))
      mode_NE x"
proof -
  have finite:
    "Conversion_IEEE_Float.is_finite_Float
      TYPE(('e, 'f) IEEE.float)
      (qcp_flt_round_float
        (qcp_ieee_emin TYPE(('e, 'f) IEEE.float))
        (qcp_ieee_precision TYPE(('e, 'f) IEEE.float))
        mode_NE x)"
    by (rule qcp_round_nearest_even_payload_finite[
        OF exponent_width fraction_bias inside])
  have branch:
    "(qcp_round_nearest_even x :: ('e, 'f) IEEE.float) =
     Conversion_IEEE_Float.of_finite_Float
      (qcp_flt_round_float
        (qcp_ieee_emin TYPE(('e, 'f) IEEE.float))
        (qcp_ieee_precision TYPE(('e, 'f) IEEE.float))
        mode_NE x)"
    using inside by (auto simp: qcp_round_nearest_even_def abs_less_iff)
  show ?thesis
    unfolding branch
    using Conversion_IEEE_Float.valof_of_finite_Float[OF finite]
      qcp_flt_round_float_value
    by simp
qed

lemma qcp_round_nearest_even_value32:
  assumes "\<bar>x\<bar> < IEEE.threshold TYPE(qcp_ieee32)"
  shows "IEEE.valof (qcp_round_nearest_even x :: qcp_ieee32) =
    qcp_flt_round (-149) 24 mode_NE x"
  using qcp_round_nearest_even_value[
      where 'e=8 and 'f=23 and x=x]
    assms
  by (simp add: qcp_ieee_emin_def qcp_ieee_precision_def IEEE.bias_def)

lemma qcp_round_nearest_even_value64:
  assumes "\<bar>x\<bar> < IEEE.threshold TYPE(qcp_ieee64)"
  shows "IEEE.valof (qcp_round_nearest_even x :: qcp_ieee64) =
    qcp_flt_round (-1074) 53 mode_NE x"
  using qcp_round_nearest_even_value[
      where 'e=11 and 'f=52 and x=x]
    assms
  by (simp add: qcp_ieee_emin_def qcp_ieee_precision_def IEEE.bias_def)

lemma qcp_round_nearest_even_value128:
  assumes "\<bar>x\<bar> < IEEE.threshold TYPE(qcp_ieee128)"
  shows "IEEE.valof (qcp_round_nearest_even x :: qcp_ieee128) =
    qcp_flt_round (-16494) 113 mode_NE x"
  using qcp_round_nearest_even_value[
      where 'e=15 and 'f=112 and x=x]
    assms
  by (simp add: qcp_ieee_emin_def qcp_ieee_precision_def IEEE.bias_def)

lemma qcp_flt_round_exact_if_generic:
  assumes generic: "qcp_generic_format emin precision x"
  shows "qcp_flt_round emin precision mode x = x"
proof -
  obtain mantissa where mantissa:
    "x = of_int mantissa *
      qcp_scale2 (qcp_cexp emin precision x)"
    using generic unfolding qcp_generic_format_def by blast
  have scale_nonzero:
    "qcp_scale2 (qcp_cexp emin precision x) \<noteq> 0"
    using qcp_scale2_pos[of "qcp_cexp emin precision x"] by linarith
  have quotient:
    "x / qcp_scale2 (qcp_cexp emin precision x) = of_int mantissa"
    using mantissa scale_nonzero by (simp add: field_simps)
  show ?thesis
    unfolding qcp_flt_round_def Let_def
    using mantissa quotient by simp
qed

lemma qcp_generic_format_minimum_grid:
  assumes "0 < precision"
  shows "qcp_generic_format emin precision (qcp_scale2 emin)"
proof -
  have exponent:
    "qcp_cexp emin precision
      (of_int (1::int) * qcp_scale2 emin) = emin"
    apply (rule qcp_cexp_subnormal_grid)
    subgoal by simp
    subgoal by simp
    subgoal using assms
      by (simp add: qcp_scale2_nat)
    done
  have generic:
    "qcp_generic_format emin precision
      (of_int (1::int) * qcp_scale2 emin)"
    by (rule qcp_generic_format_gridI[OF exponent])
  show ?thesis using generic by simp
qed

lemma qcp_valof_minimum_subnormal:
  "IEEE.valof
      (qcp_float_of_bits 1 :: ('e::len, 'f::len) IEEE.float) =
   qcp_scale2
      (qcp_ieee_emin TYPE(('e, 'f) IEEE.float))"
proof -
  let ?n = "(2::nat) ^ (LENGTH('e) - 1)"
  have n_positive: "0 < ?n" by simp
  have n_suc: "?n = Suc (?n - 1)" using n_positive by simp
  have power_step:
    "(2::real) powr real ?n = 2 * 2 ^ (?n - 1)"
  proof -
    have powr_eq: "(2::real) powr real ?n = 2 ^ ?n"
      by (rule powr_realpow) simp
    have power_eq: "(2::real) ^ ?n = 2 * 2 ^ (?n - 1)"
    proof -
      have "(2::real) ^ ?n = 2 ^ Suc (?n - 1)"
        by (rule arg_cong[where f="\<lambda>n. (2::real)^n", OF n_suc])
      also have "... = 2 * 2 ^ (?n - 1)"
        using power_Suc[of "(2::real)" "?n - 1"]
        by (simp add: mult.commute)
      finally show ?thesis .
    qed
    show ?thesis using powr_eq power_eq by simp
  qed
  show ?thesis
    unfolding valof_eq qcp_ieee_emin_def qcp_scale2_powr
      IEEE.bias_def
    using power_step
    by (simp add: powr_diff powr_add powr_realpow field_simps)
qed

lemma qcp_round_nearest_even_exact_minimum_subnormal:
  assumes exponent_width: "1 < LENGTH('e)"
    and fraction_bias:
      "LENGTH('f) \<le> IEEE.bias TYPE(('e::len, 'f::len) IEEE.float)"
  shows "IEEE.valof
      (qcp_round_nearest_even
        (IEEE.valof (qcp_float_of_bits 1 :: ('e, 'f) IEEE.float)) ::
          ('e, 'f) IEEE.float) =
    IEEE.valof (qcp_float_of_bits 1 :: ('e, 'f) IEEE.float)"
proof -
  let ?x =
    "IEEE.valof (qcp_float_of_bits 1 :: ('e, 'f) IEEE.float)"
  let ?emin = "qcp_ieee_emin TYPE(('e, 'f) IEEE.float)"
  let ?precision = "qcp_ieee_precision TYPE(('e, 'f) IEEE.float)"
  have finite:
    "IEEE.is_finite (qcp_float_of_bits 1 :: ('e, 'f) IEEE.float)"
    by (simp add: IEEE.is_finite_def IEEE.is_denormal_def)
  have x_positive: "0 < ?x"
    unfolding qcp_valof_minimum_subnormal by simp
  have x_upper:
    "?x < IEEE.threshold TYPE(('e, 'f) IEEE.float)"
    by (rule float_val_lt_threshold[OF finite exponent_width])
  have inside:
    "\<bar>?x\<bar> < IEEE.threshold TYPE(('e, 'f) IEEE.float)"
    using x_positive x_upper by simp
  have value_eq:
    "IEEE.valof (qcp_round_nearest_even ?x :: ('e, 'f) IEEE.float) =
     qcp_flt_round ?emin ?precision mode_NE ?x"
    by (rule qcp_round_nearest_even_value[
        OF exponent_width fraction_bias inside])
  have generic: "qcp_generic_format ?emin ?precision ?x"
    unfolding qcp_valof_minimum_subnormal
    apply (rule qcp_generic_format_minimum_grid)
    by (simp add: qcp_ieee_precision_def)
  have exact: "qcp_flt_round ?emin ?precision mode_NE ?x = ?x"
    by (rule qcp_flt_round_exact_if_generic[OF generic])
  show ?thesis using value_eq exact by simp
qed


end
