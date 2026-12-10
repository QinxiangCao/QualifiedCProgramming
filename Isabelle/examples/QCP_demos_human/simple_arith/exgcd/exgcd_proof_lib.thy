theory exgcd_proof_lib imports exgcd_goal begin

lemma gcd_rem_general__exgcd_all:
  "gcd (b::int) (zrem a b) = gcd a b"
  using gcd_add_mult[of b "- zquot a b" a]
  by (simp add: zrem_as_difference algebra_simps gcd.commute)

lemma quot_nonneg_general__exgcd_all:
  "0 \<le> a \<Longrightarrow> 0 < b \<Longrightarrow> zquot a b = a div b"
  by (rule zquot_pos_pos)

lemma abs_quot_general__exgcd_all:
  "abs (zquot a b) = abs a div abs b"
  unfolding zquot_def signed_divide_int_def
  by (cases "a = 0"; cases "b = 0")
    (simp_all add: abs_mult abs_sgn_eq_1 abs_of_nonneg pos_imp_zdiv_nonneg_iff)

lemma abs_rem_general__exgcd_all:
  "abs (zrem a b) = abs a mod abs b"
  unfolding zrem_def signed_modulo_int_def
  by (cases "a = 0"; cases "b = 0")
    (simp_all add: abs_mult abs_sgn_eq_1 abs_of_nonneg)

lemma scaled_div_bound_general__exgcd_all:
  fixes x n g :: int
  assumes "0 < g" "x \<le> n div g"
  shows "x*g \<le> n"
proof -
  have "x*g \<le> (n div g)*g"
    using mult_right_mono[OF assms(2), of g] assms(1) by simp
  also have "(n div g)*g \<le> n"
    using pos_mod_sign[OF assms(1), of n] div_mult_mod_eq[of n g] by linarith
  finally show ?thesis .
qed

lemma recursive_bounds_general__exgcd_all:
  fixes a b X Y :: int
  assumes b: "b \<noteq> 0"
    and X: "abs X \<le> zquot (abs (zrem a b)) (gcd b (zrem a b))"
    and Y: "abs Y \<le> zquot (abs b) (gcd b (zrem a b))"
  shows "abs (X-zquot a b*Y) \<le> zquot (abs a) (gcd a b)"
    and "abs (zquot a b*Y) \<le> abs a"
proof -
  let ?g = "gcd a b"
  let ?q = "abs (zquot a b)"
  have g: "0 < ?g" using b by simp
  have XB: "abs X * ?g \<le> abs (zrem a b)"
    using X g unfolding gcd_rem_general__exgcd_all
    by (intro scaled_div_bound_general__exgcd_all) (simp_all add: quot_nonneg_general__exgcd_all)
  have YB: "abs Y * ?g \<le> abs b"
    using Y g unfolding gcd_rem_general__exgcd_all
    by (intro scaled_div_bound_general__exgcd_all) (simp_all add: quot_nonneg_general__exgcd_all)
  have D: "?q * abs b + abs (zrem a b) = abs a"
    by (simp add: abs_quot_general__exgcd_all abs_rem_general__exgcd_all div_mult_mod_eq)
  have triangle: "abs (X-zquot a b*Y) \<le> abs X + ?q*abs Y"
    using abs_triangle_ineq4[of X "zquot a b*Y"] by (simp add: abs_mult)
  have "abs (X-zquot a b*Y)*?g \<le> (abs X+?q*abs Y)*?g"
    using mult_right_mono[OF triangle, of ?g] g by simp
  also have "(abs X+?q*abs Y)*?g \<le> abs (zrem a b)+?q*abs b"
    using add_mono[OF XB mult_left_mono[OF YB abs_ge_zero[of "zquot a b"]]]
    by (simp add: algebra_simps)
  also have "... = abs a" using D by linarith
  finally have B: "abs (X-zquot a b*Y)*?g \<le> abs a" .
  have "abs (X-zquot a b*Y) \<le> abs a div ?g"
    using zdiv_mono1[OF B, of ?g] g by simp
  then show "abs (X-zquot a b*Y) \<le> zquot (abs a) ?g"
    using g by (simp add: quot_nonneg_general__exgcd_all)
  have G1: "1 \<le> ?g" using g by linarith
  have "abs Y \<le> abs Y*?g"
    using mult_left_mono[OF G1 abs_ge_zero[of Y]] by simp
  with YB have y: "abs Y \<le> abs b" by linarith
  have "?q*abs Y \<le> ?q*abs b" by (rule mult_left_mono[OF y]) simp
  also have "... \<le> abs a" using D by linarith
  finally show "abs (zquot a b*Y) \<le> abs a" by (simp add: abs_mult)
qed

lemma machine_bounds_general__exgcd_all:
  fixes a b X Y :: int
  assumes b: "b \<noteq> 0"
    and X: "abs X \<le> zquot (abs (zrem a b)) (gcd b (zrem a b))"
    and Y: "abs Y \<le> zquot (abs b) (gcd b (zrem a b))"
    and lo: "-2147483648 < a" and hi: "a \<le> 2147483647"
  shows "X-zquot a b*Y \<le> 2147483647"
    and "-2147483648 \<le> X-zquot a b*Y"
    and "zquot a b*Y \<le> 2147483647"
    and "-2147483648 \<le> zquot a b*Y"
proof -
  have g: "0 < gcd a b" using b by simp
  have D: "zquot (abs a) (gcd a b) \<le> abs a"
    using g by (cases "a = 0")
      (simp_all add: quot_nonneg_general__exgcd_all int_div_le_self)
  have A: "abs a \<le> 2147483647" using lo hi by linarith
  have Z: "abs (X-zquot a b*Y) \<le> 2147483647"
    using recursive_bounds_general__exgcd_all(1)[OF b X Y] D A by linarith
  have Q: "abs (zquot a b*Y) \<le> 2147483647"
    using recursive_bounds_general__exgcd_all(2)[OF b X Y] A by linarith
  show "X-zquot a b*Y \<le> 2147483647" using Z by linarith
  show "-2147483648 \<le> X-zquot a b*Y" using Z by linarith
  show "zquot a b*Y \<le> 2147483647" using Q by linarith
  show "-2147483648 \<le> zquot a b*Y" using Q by linarith
qed

lemma bezout_step_general__exgcd_all:
  fixes a b X Y :: int
  assumes "b*X + zrem a b*Y = gcd b (zrem a b)"
  shows "a*Y + b*(X-zquot a b*Y) = gcd a b"
proof -
  have E: "b*X + zrem a b*Y = gcd a b"
    using assms by (simp only: gcd_rem_general__exgcd_all)
  show ?thesis using E unfolding zrem_as_difference
    by (simp add: algebra_simps)
qed

lemma abs_quot_terminal__exgcd_all:
  "abs (zquot a b) = abs a div abs b"
proof -
  have N: "0 \<le> abs a div abs b"
    by (cases "b=0") (simp_all add: pos_imp_zdiv_nonneg_iff)
  show ?thesis using N
    by (auto simp: zquot_def signed_divide_int_def abs_mult sgn_if)
qed

lemma gcd_rem_terminal__exgcd_all:
  "gcd (b::int) (zrem a b) = gcd a b"
proof -
  have "gcd b (a - zquot a b * b) = gcd b a"
    using gcd_add_mult[of b "- zquot a b" a]
    by (simp add: algebra_simps)
  then show ?thesis by (simp add: zrem_as_difference gcd.commute)
qed

lemma quotient_bound_terminal__exgcd_all:
  fixes a b Y :: int
  assumes "abs Y \<le> 1" "-2147483648 < a" "a \<le> 2147483647"
  shows "-2147483648 \<le> zquot a b * Y \<and> zquot a b * Y \<le> 2147483647 \<and>
    -2147483648 \<le> - (zquot a b * Y) \<and> - (zquot a b * Y) \<le> 2147483647"
proof -
  have Q: "abs (zquot a b) \<le> abs a"
    using sdiv_int_range[of a b] unfolding zquot_def by auto
  have A: "abs a \<le> 2147483647" using assms by linarith
  have "abs (zquot a b * Y) \<le> abs (zquot a b) * 1"
    unfolding abs_mult by (rule mult_left_mono[OF assms(1)]) simp
  with Q A show ?thesis by linarith
qed

lemma terminal_bounds_terminal__exgcd_all:
  fixes a b Y :: int
  assumes B: "b \<noteq> 0" and R: "zrem a b \<noteq> 0"
    and E: "zrem a b * Y = gcd b (zrem a b)" and Y: "abs Y \<le> 1"
  shows "abs (zquot a b * Y) \<le> zquot (abs a) (gcd a b) \<and>
    abs Y \<le> zquot (abs b) (gcd a b) \<and>
    a * Y + b * (-(zquot a b * Y)) = gcd a b"
proof -
  let ?r = "zrem a b"
  let ?g = "gcd a b"
  have G: "0 < ?g" using B by simp
  have EC: "?r * Y = ?g" using E by (simp add: gcd_rem_terminal__exgcd_all)
  have YC: "Y=-1 \<or> Y=0 \<or> Y=1" using Y by linarith
  have AY: "abs Y = 1" using YC EC G by auto
  have GB: "?g \<le> abs b"
    using gcd_le2_int[where a=a and b="abs b"] B by simp
  have QB: "abs (zquot a b) * abs b \<le> abs a"
  proof -
    have "(abs a div abs b) * abs b + abs a mod abs b = abs a" by simp
    moreover have "0 \<le> abs a mod abs b" using B by simp
    ultimately show ?thesis unfolding abs_quot_terminal__exgcd_all by linarith
  qed
  have QG: "abs (zquot a b) * ?g \<le> abs a"
    using mult_left_mono[OF GB, of "abs (zquot a b)"] QB by simp
  have DQ: "abs (zquot a b) \<le> abs a div ?g"
  proof -
    have "abs (zquot a b) * ?g div ?g \<le> abs a div ?g"
      by (rule zdiv_mono1[OF QG]) (use G in simp)
    then show ?thesis using G B by simp
  qed
  have DB: "1 \<le> abs b div ?g"
    using zdiv_mono1[OF GB, of ?g] G B by simp
  have ZA: "zquot (abs a) ?g = abs a div ?g"
    by (rule zquot_pos_pos) (use G in auto)
  have ZB: "zquot (abs b) ?g = abs b div ?g"
    by (rule zquot_pos_pos) (use G in auto)
  have ID: "a * Y + b * (-(zquot a b * Y)) = ?g"
    using EC zquot_rem_recompose[of a b] by (simp add: zrem_as_difference algebra_simps)
  show ?thesis using DQ DB AY ID by (simp add: abs_mult ZA ZB)
qed

lemma gcd_zrem_base__exgcd_all:
  "gcd (y::int) (zrem x y) = gcd x y"
proof -
  have "gcd y (x - zquot x y * y) = gcd y x"
    using gcd_add_mult[of y "- zquot x y" x]
    by (simp add: algebra_simps)
  then show ?thesis by (simp add: zrem_as_difference gcd.commute)
qed

lemma rem_bounds_precondition__exgcd_all:
  fixes a b :: int
  assumes "b \<noteq> 0" "-2147483648 < b" "b \<le> 2147483647"
  shows "-2147483648 < zrem a b" "zrem a b \<le> 2147483647"
proof -
  have B: "abs b \<le> 2147483647"
  proof (cases "0 \<le> b")
    case True
    then show ?thesis using assms(3) by (simp add: abs_of_nonneg)
  next
    case False
    have "-b \<le> 2147483647" using assms(2) by linarith
    then show ?thesis using False by (simp add: abs_of_neg)
  qed
  have R: "-abs b + 1 \<le> zrem a b" "zrem a b \<le> abs b - 1"
    using smod_int_range[OF assms(1), of a] unfolding zrem_def by auto
  show "-2147483648 < zrem a b" using B R by linarith
  show "zrem a b \<le> 2147483647" using B R by linarith
qed

lemma frame_all_weakening__exgcd_all:
  fixes join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and P :: "'m set" and Q R :: "'a \<Rightarrow> 'm set"
  assumes S: "PrimitiveRuleSig join is_unit" and QR: "\<And>r. Q r \<subseteq> R r"
  shows "DerivedNamesSig.derivable1 P
    (DerivedNamesSig.sepcon join P
      (DerivedNamesSig.allp (\<lambda>r. DerivedNamesSig.wand join (Q r) (R r))))"
proof -
  interpret S: PrimitiveRuleSig join is_unit by fact
  show ?thesis unfolding DerivedNamesSig.derivable1_def
  proof (intro allI impI)
    fix m assume P: "m \<in> P"
    obtain u where U: "is_unit u" and J: "join m u m"
      using S.unit_join by blast
    have W: "u \<in> DerivedNamesSig.allp
      (\<lambda>r. DerivedNamesSig.wand join (Q r) (R r))"
      unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def
      using QR U S.unit_spec S.join_comm by blast
    show "m \<in> DerivedNamesSig.sepcon join P
      (DerivedNamesSig.allp (\<lambda>r. DerivedNamesSig.wand join (Q r) (R r)))"
      unfolding DerivedNamesSig.sepcon_def using P J W by blast
  qed
qed
end
