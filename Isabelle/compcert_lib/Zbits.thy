theory Zbits
  imports "./Coqlib" "HOL-Library.Log_Nat" "HOL.Bit_Operations"
begin

context
  fixes m :: int
begin

definition eqmod :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "eqmod a b \<longleftrightarrow> (\<exists>k. a = b + k * m)"

lemma eqmod_refl [simp]: "eqmod a a"
  by (auto simp: eqmod_def)

lemma eqmod_refl2: "a = b \<Longrightarrow> eqmod a b"
  by (simp add: eqmod_def)

lemma eqmod_sym:
  assumes "eqmod a b"
  shows "eqmod b a"
proof -
  from assms obtain k where h: "a = b + k * m"
    unfolding eqmod_def by blast
  have "b = a + (-k) * m" using h by (simp add: algebra_simps)
  then show ?thesis unfolding eqmod_def by blast
qed

lemma eqmod_trans:
  assumes "eqmod a b" "eqmod b c"
  shows "eqmod a c"
proof -
  from assms obtain k ka where h: "a = b + k * m" "b = c + ka * m"
    unfolding eqmod_def by blast
  have "a = c + (k + ka) * m" using h by (simp add: algebra_simps)
  then show ?thesis unfolding eqmod_def by blast
qed

lemma eqmod_mod_eq_aux:
  assumes positive: "0 < m" and related: "eqmod a b"
  shows "a mod m = b mod m"
proof -
  from related obtain k where equation: "a = b + k*m"
    unfolding eqmod_def by blast
  show ?thesis unfolding equation by (simp add: mod_add_right_eq)
qed

lemma eqmod_small_eq:
  assumes positive: "0 < m" and related: "eqmod a b"
    and arange: "0 \<le> a" "a < m" and brange: "0 \<le> b" "b < m"
  shows "a = b"
proof -
  have mods: "a mod m = b mod m" by (rule eqmod_mod_eq_aux[OF positive related])
  have amod: "a mod m = a"
    by (rule mod_pos_pos_trivial[OF arange(1) arange(2)])
  have bmod: "b mod m = b"
    by (rule mod_pos_pos_trivial[OF brange(1) brange(2)])
  show ?thesis using mods amod bmod by simp
qed

lemma eqmod_mod_eq:
  assumes "0 < m" "eqmod a b"
  shows "a mod m = b mod m"
  by (rule eqmod_mod_eq_aux[OF assms])

lemma eqmod_mod:
  assumes "0 < m"
  shows "eqmod a (a mod m)"
proof -
  have decomposition: "a = a mod m + (a div m)*m"
    using div_mult_mod_eq[of a m] by (simp add: add.commute)
  show ?thesis unfolding eqmod_def using decomposition by blast
qed

lemma eqmod_add:
  "eqmod a b \<Longrightarrow> eqmod c d \<Longrightarrow> eqmod (a+c) (b+d)"
proof -
  assume ab: "eqmod a b" and cd: "eqmod c d"
  from ab obtain k where a: "a=b+k*m" unfolding eqmod_def by blast
  from cd obtain q where c: "c=d+q*m" unfolding eqmod_def by blast
  show ?thesis unfolding eqmod_def
    by (intro exI[of _ "k+q"]) (simp add: a c algebra_simps)
qed

lemma eqmod_neg:
  "eqmod a b \<Longrightarrow> eqmod (-a) (-b)"
proof -
  assume "eqmod a b"
  then obtain k where a: "a=b+k*m" unfolding eqmod_def by blast
  show ?thesis unfolding eqmod_def
    by (intro exI[of _ "-k"]) (simp add: a algebra_simps)
qed

lemma eqmod_sub:
  "eqmod a b \<Longrightarrow> eqmod c d \<Longrightarrow> eqmod (a-c) (b-d)"
proof -
  assume ab: "eqmod a b" and cd: "eqmod c d"
  from ab obtain k where a: "a=b+k*m" unfolding eqmod_def by blast
  from cd obtain q where c: "c=d+q*m" unfolding eqmod_def by blast
  show ?thesis unfolding eqmod_def
    by (intro exI[of _ "k-q"]) (simp add: a c algebra_simps)
qed

lemma eqmod_mult:
  assumes ac: "eqmod a c" and bd: "eqmod b d"
  shows "eqmod (a*b) (c*d)"
proof -
  from ac obtain k where a: "a = c + k*m" unfolding eqmod_def by blast
  from bd obtain q where b: "b = d + q*m" unfolding eqmod_def by blast
  have equation:
    "a*b = c*d + (k*q*m + c*q + k*d)*m"
    unfolding a b by (simp add: algebra_simps)
  show ?thesis unfolding eqmod_def using equation by blast
qed

end

lemma eqmod_divides:
  assumes related: "eqmod n a b" and divides: "m dvd n"
  shows "eqmod m a b"
proof -
  from related obtain k where a: "a = b + k*n" unfolding eqmod_def by blast
  from divides obtain q where n: "n = m*q" unfolding dvd_def by blast
  show ?thesis unfolding eqmod_def a n
    by (intro exI[of _ "k*q"]) (simp add: algebra_simps)
qed

definition P_mod_two_p :: "positive \<Rightarrow> nat \<Rightarrow> int" where
  "P_mod_two_p p n = int (positive_nat p) mod two_power_nat n"

definition Z_mod_two_p :: "int \<Rightarrow> nat \<Rightarrow> int" where
  "Z_mod_two_p x n = x mod two_power_nat n"

lemma P_mod_two_p_range:
  "0 \<le> P_mod_two_p p n \<and> P_mod_two_p p n < two_power_nat n"
proof -
  have positive: "0 < two_power_nat n" by (rule two_power_nat_pos)
  show ?thesis unfolding P_mod_two_p_def using positive by simp
qed

lemma P_mod_two_p_eq:
  "P_mod_two_p p n = int (positive_nat p) mod two_power_nat n"
  by (simp add: P_mod_two_p_def)

lemma Z_mod_two_p_range:
  "0 \<le> Z_mod_two_p x n \<and> Z_mod_two_p x n < two_power_nat n"
proof -
  have positive: "0 < two_power_nat n" by (rule two_power_nat_pos)
  show ?thesis unfolding Z_mod_two_p_def using positive by simp
qed

lemma Z_mod_two_p_eq:
  "Z_mod_two_p x n = x mod two_power_nat n"
  by (simp add: Z_mod_two_p_def)

definition Zshiftin :: "bool \<Rightarrow> int \<Rightarrow> int" where
  "Zshiftin b x = 2*x + (if b then 1 else 0)"

definition Ztestbit :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "Ztestbit x i \<longleftrightarrow> (0 \<le> i \<and> bit x (nat i))"

lemma Ztestbit_0: "\<not> Ztestbit 0 i"
  by (simp add: Ztestbit_def)

lemma Ztestbit_1:
  "Ztestbit 1 i \<longleftrightarrow> (i = 0)"
proof (cases "i < 0")
  case True
  then show ?thesis by (simp add: Ztestbit_def)
next
  case False
  then have nonnegative: "0 \<le> i" by simp
  show ?thesis
  proof (cases "i = 0")
    case True
    then show ?thesis by (simp add: Ztestbit_def)
  next
    case False
    with nonnegative have "0 < nat i" by simp
    then show ?thesis by (simp add: Ztestbit_def bit_int_def)
  qed
qed

lemma Ztestbit_m1:
  "0 \<le> i \<Longrightarrow> Ztestbit (-1) i"
  by (simp add: Ztestbit_def)

lemma Zshiftin_spec:
  "Zshiftin b x = 2*x + (if b then 1 else 0)"
  by (simp add: Zshiftin_def)

lemma Zshiftin_inj:
  "Zshiftin b1 x1 = Zshiftin b2 x2 \<Longrightarrow> b1 = b2 \<and> x1 = x2"
  unfolding Zshiftin_def by (cases b1; cases b2; auto; presburger)

lemma Zdecomp:
  "x = Zshiftin (odd x) (x div 2)"
  using div_mult_mod_eq[of x 2]
  by (cases "odd x")
    (simp_all add: Zshiftin_def mod_2_eq_odd algebra_simps)

lemma Ztestbit_shiftin:
  assumes "0 \<le> i"
  shows "Ztestbit (Zshiftin b x) i =
    (if i = 0 then b else Ztestbit x (i - 1))"
proof (cases "i = 0")
  case True
  then show ?thesis
    by (cases b; simp add: Ztestbit_def Zshiftin_def bit_int_def)
next
  case False
  have predecessor: "0 \<le> i - 1" using assms False by linarith
  have nat_succ: "nat i = Suc (nat (i - 1))" using assms False by simp
  show ?thesis using assms False predecessor nat_succ
    by (cases b; simp add: Ztestbit_def Zshiftin_def bit_Suc)
qed

lemma Ztestbit_shiftin_base:
  "Ztestbit (Zshiftin b x) 0 = b"
  by (cases b; simp add: Ztestbit_def Zshiftin_def bit_int_def)

lemma Ztestbit_shiftin_succ:
  assumes "0 \<le> i"
  shows "Ztestbit (Zshiftin b x) (i+1) = Ztestbit x i"
proof -
  have nat_succ: "nat (i+1) = Suc (nat i)" using assms by simp
  show ?thesis using assms
    by (cases b; simp add: Ztestbit_def Zshiftin_def nat_succ bit_Suc)
qed

lemma nonnegative_int_less_induct:
  assumes nonnegative: "0 \<le> x"
    and step: "\<And>x::int. 0 \<le> x \<Longrightarrow>
      (\<And>y::int. 0 \<le> y \<Longrightarrow> y < x \<Longrightarrow> P y) \<Longrightarrow> P x"
  shows "P x"
proof -
  have all_nat: "\<And>n::nat. P (int n)"
  proof -
    fix n
    show "P (int n)"
    proof (induction n rule: less_induct)
      case (less n)
      show ?case
      proof (rule step)
        show "0 \<le> int n" by simp
      next
        fix y :: int
        assume y_nonnegative: "0 \<le> y" and y_less: "y < int n"
        have "nat y < n" using y_nonnegative y_less by simp
        then have p_nat: "P (int (nat y))" by (rule less.IH)
        have y_representation: "y = int (nat y)" using y_nonnegative by simp
        show "P y" using p_nat y_representation by simp
      qed
    qed
  qed
  have "x = int (nat x)" using nonnegative by simp
  then show ?thesis using all_nat[of "nat x"] by simp
qed

lemma Zshiftin_ind:
  assumes base: "P 0"
    and step: "\<And>b x. 0 \<le> x \<Longrightarrow> P x \<Longrightarrow> P (Zshiftin b x)"
    and nonnegative: "0 \<le> x"
  shows "P x"
proof (rule nonnegative_int_less_induct[OF nonnegative])
  fix z :: int
  assume z_nonnegative: "0 \<le> z"
    and smaller: "\<And>y::int. 0 \<le> y \<Longrightarrow> y < z \<Longrightarrow> P y"
  show "P z"
  proof (cases "z = 0")
    case True
    then show ?thesis by (simp add: base)
  next
    case False
    with z_nonnegative have z_positive: "0 < z" by simp
    let ?q = "z div 2"
    have q_nonnegative: "0 \<le> ?q" using z_nonnegative by simp
    have q_less: "?q < z" using z_positive by simp
    have "P ?q" by (rule smaller[OF q_nonnegative q_less])
    then have p_expanded: "P (Zshiftin (odd z) ?q)"
      by (rule step[OF q_nonnegative])
    have decomposition: "Zshiftin (odd z) ?q = z"
      using Zdecomp[of z] by (rule sym)
    have predicate_equality: "P (Zshiftin (odd z) ?q) = P z"
      by (rule arg_cong[OF decomposition])
    show ?thesis using p_expanded predicate_equality by simp
  qed
qed

lemma Zshiftin_pos_ind:
  assumes base: "P 1"
    and step: "\<And>b x. 0 < x \<Longrightarrow> P x \<Longrightarrow> P (Zshiftin b x)"
    and positive: "0 < x"
  shows "P x"
proof -
  have zero_or: "z = 0 \<or> P z" if "0 \<le> z" for z
  proof (rule Zshiftin_ind[OF _ _ that])
    show "0 = 0 \<or> P 0" by simp
  next
    fix b z
    assume z_nonnegative: "0 \<le> z" and ih: "z = 0 \<or> P z"
    show "Zshiftin b z = 0 \<or> P (Zshiftin b z)"
    proof (cases "z = 0")
      case True
      then show ?thesis using base by (cases b) (simp_all add: Zshiftin_def)
    next
      case False
      with z_nonnegative ih have z_positive: "0 < z" and pz: "P z" by auto
      have "P (Zshiftin b z)" by (rule step[OF z_positive pz])
      then show ?thesis by (rule disjI2)
    qed
  qed
  show ?thesis using zero_or[of x] positive by auto
qed

lemma Ztestbit_eq:
  assumes "0 \<le> i"
  shows "Ztestbit x i =
    (if i = 0 then odd x else Ztestbit (x div 2) (i - 1))"
proof -
  have decomposition: "x = Zshiftin (odd x) (x div 2)" by (rule Zdecomp)
  show ?thesis
    by (subst decomposition, rule Ztestbit_shiftin[OF assms])
qed

lemma Ztestbit_base: "Ztestbit x 0 = odd x"
  by (simp add: Ztestbit_def bit_0 odd_iff_mod_2_eq_one)

lemma Ztestbit_succ:
  assumes "0 \<le> i"
  shows "Ztestbit x (i + 1) = Ztestbit (x div 2) i"
  using Ztestbit_eq[of "i + 1" x] assms by simp

lemma eqmod_same_bits:
  assumes same:
    "\<And>i. 0 \<le> i \<Longrightarrow> i < int n \<Longrightarrow>
      Ztestbit x i = Ztestbit y i"
  shows "eqmod (two_power_nat n) x y"
proof -
  have take_equal: "take_bit n x = take_bit n y"
  proof (rule bit_eqI)
    fix k
    show "bit (take_bit n x) k = bit (take_bit n y) k"
    proof (cases "k < n")
      case True
      have "Ztestbit x (int k) = Ztestbit y (int k)"
        by (rule same) (use True in simp_all)
      with True show ?thesis
        by (simp add: Ztestbit_def bit_take_bit_iff)
    next
      case False
      then show ?thesis by (simp add: bit_take_bit_iff)
    qed
  qed
  let ?m = "two_power_nat n"
  have m_positive: "0 < ?m" by (rule two_power_nat_pos)
  have mod_equal: "x mod ?m = y mod ?m"
    using take_equal by (simp add: two_power_nat_def take_bit_eq_mod)
  have x_decomposition: "x = (x div ?m) * ?m + x mod ?m"
    using div_mult_mod_eq[of x ?m] by (simp add: mult.commute)
  have y_decomposition: "y = (y div ?m) * ?m + y mod ?m"
    using div_mult_mod_eq[of y ?m] by (simp add: mult.commute)
  have decomposition:
      "x = y + (x div ?m - y div ?m) * ?m"
  proof -
    have "x = (x div ?m) * ?m + x mod ?m"
      by (rule x_decomposition)
    also have "... = (x div ?m) * ?m + y mod ?m"
      using mod_equal by simp
    also have "... = ((y div ?m) * ?m + y mod ?m) +
        (x div ?m - y div ?m) * ?m"
      by (simp add: algebra_simps)
    also have "... = y + (x div ?m - y div ?m) * ?m"
      using y_decomposition by simp
    finally show ?thesis .
  qed
  show ?thesis unfolding eqmod_def using decomposition by blast
qed

lemma same_bits_eqmod:
  assumes related: "eqmod (two_power_nat n) x y"
    and range: "0 \<le> i" "i < int n"
  shows "Ztestbit x i = Ztestbit y i"
proof -
  have modulus_positive: "0 < two_power_nat n" by (rule two_power_nat_pos)
  have mod_equal: "x mod two_power_nat n = y mod two_power_nat n"
    by (rule eqmod_mod_eq[OF modulus_positive related])
  have nat_i: "nat i < n" using range by simp
  have bit_equal:
      "bit (take_bit n x) (nat i) = bit (take_bit n y) (nat i)"
    using mod_equal
    by (simp add: two_power_nat_def take_bit_eq_mod)
  show ?thesis using range nat_i bit_equal
    by (simp add: Ztestbit_def bit_take_bit_iff)
qed

lemma equal_same_bits:
  assumes "\<And>i. 0 \<le> i \<Longrightarrow> Ztestbit x i = Ztestbit y i"
  shows "x = y"
proof (rule bit_eqI)
  fix n
  have "Ztestbit x (int n) = Ztestbit y (int n)"
    by (rule assms) simp
  then show "bit x n = bit y n"
    by (simp add: Ztestbit_def)
qed

lemma Z_one_complement:
  assumes "0 \<le> i"
  shows "Ztestbit (-x-1) i = (\<not> Ztestbit x i)"
  using assms
  by (simp add: Ztestbit_def bit_not_int_iff')

lemma Ztestbit_push_bit:
  assumes "0 \<le> i" "0 \<le> shift"
  shows "Ztestbit (push_bit (nat shift) x) i =
    (if i < shift then False else Ztestbit x (i-shift))"
proof (cases "i < shift")
  case True
  have nat_less: "nat i < nat shift" using assms True by simp
  have not_le: "\<not> (nat shift \<le> nat i)"
    using nat_less by (simp add: not_le)
  show ?thesis using assms True nat_less not_le
    by (simp add: Ztestbit_def bit_push_bit_iff_int)
next
  case False
  have nat_le: "nat shift \<le> nat i" using assms False by simp
  have nat_diff: "nat (i-shift) = nat i - nat shift"
    using assms False by simp
  show ?thesis using assms False nat_le nat_diff
    by (simp add: Ztestbit_def bit_push_bit_iff_int)
qed

lemma Ztestbit_drop_bit:
  assumes "0 \<le> i" "0 \<le> shift"
  shows "Ztestbit (drop_bit (nat shift) x) i = Ztestbit x (i+shift)"
proof -
  have nat_add: "nat (i+shift) = nat i + nat shift" using assms by simp
  show ?thesis using assms nat_add
    by (simp add: Ztestbit_def bit_drop_bit_eq ac_simps)
qed

lemma Ztestbit_above:
  assumes range: "0 \<le> x" "x < two_power_nat n"
    and above: "int n \<le> i"
  shows "\<not> Ztestbit x i"
proof -
  have take: "take_bit n x = x"
    using range by (simp add: two_power_nat_def take_bit_int_eq_self)
  have not_below: "\<not> nat i < n" using above by simp
  have "\<not> bit (take_bit n x) (nat i)"
    using not_below by (simp add: bit_take_bit_iff)
  then show ?thesis using above take
    by (simp add: Ztestbit_def)
qed

lemma Ztestbit_above_neg:
  assumes range: "- two_power_nat n \<le> x" "x < 0"
    and above: "int n \<le> i"
  shows "Ztestbit x i"
proof -
  let ?y = "-x-1"
  have y_range: "0 \<le> ?y" "?y < two_power_nat n" using range by linarith+
  have "\<not> Ztestbit ?y i"
    by (rule Ztestbit_above[OF y_range above])
  moreover have "Ztestbit ?y i = (\<not> Ztestbit x i)"
    using above by (simp add: Z_one_complement)
  ultimately show ?thesis by blast
qed

lemma Zsign_bit:
  assumes range: "0 \<le> x" "x < two_power_nat (Suc n)"
  shows "Ztestbit x (int n) = (\<not> x < two_power_nat n)"
proof -
  have take: "take_bit (Suc n) x = x"
    using range by (simp add: two_power_nat_def take_bit_int_eq_self)
  have decomposition:
      "x = 2^n * of_bool (bit x n) + take_bit n x"
    using take by (simp add: take_bit_Suc_from_most)
  have lower_nonnegative: "0 \<le> take_bit n x" by simp
  have lower_below: "take_bit n x < (2::int)^n" by simp
  have testbit_eq: "Ztestbit x (int n) = bit x n"
    by (simp add: Ztestbit_def)
  show ?thesis
  proof (cases "bit x n")
    case True
    have "\<not> x < two_power_nat n"
      using decomposition lower_nonnegative True
      by (simp add: two_power_nat_def; linarith)
    then show ?thesis using testbit_eq True by simp
  next
    case False
    have "x < two_power_nat n"
      using decomposition lower_below False
      by (simp add: two_power_nat_def)
    then show ?thesis using testbit_eq False by simp
  qed
qed

unbundle bit_operations_syntax

lemma Ztestbit_le:
  assumes y_nonnegative: "0 \<le> y"
    and included:
      "\<And>i. 0 \<le> i \<Longrightarrow> Ztestbit x i \<Longrightarrow> Ztestbit y i"
  shows "x \<le> y"
proof -
  have union_eq: "x OR y = y"
  proof (rule bit_eqI)
    fix n
    show "bit (x OR y) n = bit y n"
    proof (cases "bit x n")
      case True
      have x_bit: "Ztestbit x (int n)" using True by (simp add: Ztestbit_def)
      have y_bit: "Ztestbit y (int n)"
        by (rule included[OF _ x_bit]) simp
      with True show ?thesis by (simp add: bit_or_int_iff Ztestbit_def)
    next
      case False
      then show ?thesis by (simp add: bit_or_int_iff)
    qed
  qed
  have "x \<le> x OR y" by (rule or_greater_eq[OF y_nonnegative])
  then show ?thesis using union_eq by simp
qed

lemma Ztestbit_mod_two_p:
  assumes "0 \<le> n" "0 \<le> i"
  shows "Ztestbit (x mod two_p n) i =
    (if i < n then Ztestbit x i else False)"
proof -
  have nat_less: "nat i < nat n \<longleftrightarrow> i < n"
    using assms by (cases "n = 0") simp_all
  show ?thesis using assms nat_less
    by (simp add: Ztestbit_def two_p_def bit_take_bit_iff
      flip: take_bit_eq_mod)
qed

lemma Ztestbit_two_p_m1:
  assumes "0 \<le> i" "0 \<le> n"
  shows "Ztestbit (two_p n - 1) i = (i < n)"
  using assms
  by (simp add: Ztestbit_def two_p_def bit_mask_iff
      flip: mask_eq_exp_minus_1; linarith)

lemma Ztestbit_neg_two_p:
  assumes "0 \<le> n" "0 \<le> i"
  shows "Ztestbit (- two_p n) i = (\<not> i < n)"
proof -
  have representation: "- two_p n = - (two_p n - 1) - 1" by simp
  show ?thesis
    unfolding representation
    using Z_one_complement[OF assms(2), of "two_p n - 1"]
      Ztestbit_two_p_m1[OF assms(2) assms(1)]
    by simp
qed

lemma Z_add_is_or:
  assumes index_nonnegative: "0 \<le> i"
    and exclusive:
      "\<And>j. 0 \<le> j \<Longrightarrow> j \<le> i \<Longrightarrow>
        \<not> (Ztestbit x j \<and> Ztestbit y j)"
  shows "Ztestbit (x+y) i = (Ztestbit x i \<or> Ztestbit y i)"
proof -
  let ?n = "nat i"
  let ?tx = "take_bit (Suc ?n) x"
  let ?ty = "take_bit (Suc ?n) y"
  have index_representation: "int ?n = i" using index_nonnegative by simp
  have disjoint: "?tx AND ?ty = 0"
  proof (rule bit_eqI)
    fix k
    show "bit (?tx AND ?ty) k = bit 0 k"
    proof (cases "k < Suc ?n")
      case True
      have k_nat_range: "k \<le> nat i" using True by simp
      have k_range: "int k \<le> i"
      proof -
        have "int k \<le> int (nat i)"
          by (rule of_nat_mono[OF k_nat_range])
        also have "... = i" by (rule index_representation)
        finally show ?thesis .
      qed
      have no_overlap:
          "\<not> (Ztestbit x (int k) \<and> Ztestbit y (int k))"
        by (rule exclusive) (use k_range in simp_all)
      with True show ?thesis
        by (simp add: bit_and_int_iff bit_take_bit_iff Ztestbit_def)
    next
      case False
      then show ?thesis
        by (simp add: bit_and_int_iff bit_take_bit_iff)
    qed
  qed
  have addition_is_or: "?tx + ?ty = ?tx OR ?ty"
    by (rule disjunctive_add_eq_or[OF disjoint])
  have truncated_addition:
      "take_bit (Suc ?n) (?tx + ?ty) = take_bit (Suc ?n) (x+y)"
    by (rule take_bit_add)
  have bit_addition:
      "bit (x+y) ?n = bit (?tx + ?ty) ?n"
  proof -
    have "bit (take_bit (Suc ?n) (?tx + ?ty)) ?n =
        bit (take_bit (Suc ?n) (x+y)) ?n"
      by (rule arg_cong[OF truncated_addition])
    then show ?thesis by (simp add: bit_take_bit_iff)
  qed
  have "bit (x+y) ?n = (bit x ?n \<or> bit y ?n)"
    using bit_addition addition_is_or
    by (simp add: bit_or_int_iff bit_take_bit_iff)
  then have bit_result:
      "bit (x+y) ?n = (bit x ?n \<or> bit y ?n)" .
  have sum_bit: "Ztestbit (x+y) i = bit (x+y) ?n"
    using index_nonnegative unfolding Ztestbit_def by blast
  have x_bit: "Ztestbit x i = bit x ?n"
    using index_nonnegative unfolding Ztestbit_def by blast
  have y_bit: "Ztestbit y i = bit y ?n"
    using index_nonnegative unfolding Ztestbit_def by blast
  show ?thesis using bit_result sum_bit x_bit y_bit by simp
qed

unbundle no bit_operations_syntax

definition Zzero_ext :: "int \<Rightarrow> int \<Rightarrow> int" where
  "Zzero_ext n x = (if n \<le> 0 then 0 else x mod two_p n)"

definition Zsign_ext :: "int \<Rightarrow> int \<Rightarrow> int" where
  "Zsign_ext n x =
    (if n \<le> 0 then 0 else signed_take_bit (nat n - 1) x)"

definition Ziter :: "int \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a" where
  "Ziter n f x = (f ^^ nat n) x"

lemma Ziter_base:
  "n \<le> 0 \<Longrightarrow> Ziter n f x = x"
  by (simp add: Ziter_def)

lemma Ziter_succ:
  "0 \<le> n \<Longrightarrow> Ziter (n+1) f x = f (Ziter n f x)"
proof -
  assume nonnegative: "0 \<le> n"
  have nat_succ: "nat (n+1) = Suc (nat n)" using nonnegative by simp
  show ?thesis unfolding Ziter_def nat_succ by (simp add: funpow_Suc_right)
qed

lemma Znatlike_ind:
  assumes base: "\<And>n::int. n \<le> 0 \<Longrightarrow> P n"
    and step: "\<And>n::int. 0 \<le> n \<Longrightarrow> P n \<Longrightarrow> P (n+1)"
  shows "P n"
proof (cases "0 \<le> n")
  case False
  have "n \<le> 0" using False by simp
  then show ?thesis by (rule base)
next
  case True
  then have representation: "n = int (nat n)" by simp
  have all: "\<And>k. P (int k)"
  proof -
    fix k
    show "P (int k)"
    proof (induction k)
    case 0
    show ?case by (rule base) simp
    next
      case (Suc k)
      have "P (int k + 1)" by (rule step[OF _ Suc.IH]) simp
      then show ?case by (simp add: add.commute)
    qed
  qed
  have target: "P (int (nat n))" by (rule all)
  have predicate_eq: "P n = P (int (nat n))"
    by (rule arg_cong[where f=P, OF representation])
  show ?thesis using predicate_eq target by simp
qed

lemma Zzero_ext_spec:
  assumes "0 \<le> i"
  shows "Ztestbit (Zzero_ext n x) i =
    (if i < n then Ztestbit x i else False)"
proof (cases "n \<le> 0")
  case True
  then have "\<not> i < n" using assms by linarith
  with True show ?thesis
    by (simp add: Zzero_ext_def Ztestbit_def)
next
  case False
  then have n_positive: "0 < n" by linarith
  have nat_less: "nat i < nat n \<longleftrightarrow> i < n"
    using assms n_positive by simp
  show ?thesis
    using assms False nat_less
    by (simp add: Zzero_ext_def Ztestbit_def two_p_def bit_take_bit_iff
      flip: take_bit_eq_mod)
qed

lemma Zsign_ext_spec:
  assumes "0 \<le> i"
  shows "Ztestbit (Zsign_ext n x) i =
    Ztestbit x (if i < n then i else n-1)"
proof (cases "n \<le> 0")
  case True
  then show ?thesis using assms
    by (simp add: Zsign_ext_def Ztestbit_def)
next
  case False
  then have positive: "0 < n" by simp
  have predecessor_nonnegative: "0 \<le> n-1" using positive by simp
  have predecessor_nat: "nat (n-1) = nat n - 1" using positive by simp
  show ?thesis
  proof (cases "i < n")
    case True
    have index_le: "nat i \<le> nat n - 1" using assms positive True by simp
    show ?thesis using assms positive predecessor_nat index_le True
      by (simp add: Zsign_ext_def Ztestbit_def bit_signed_take_bit_iff min_def)
  next
    case False
    have predecessor_le: "nat n - 1 \<le> nat i"
      using assms positive False by simp
    show ?thesis
      using assms positive predecessor_nonnegative predecessor_nat predecessor_le False
      by (simp add: Zsign_ext_def Ztestbit_def bit_signed_take_bit_iff min_def)
  qed
qed

lemma Zzero_ext_mod:
  "0 \<le> n \<Longrightarrow> Zzero_ext n x = x mod two_p n"
  by (cases "n = 0"; simp add: Zzero_ext_def two_p_def)

lemma Zzero_ext_range:
  assumes "0 \<le> n"
  shows "0 \<le> Zzero_ext n x \<and> Zzero_ext n x < two_p n"
proof -
  have positive: "0 < two_p n" using assms by (simp add: two_p_def)
  show ?thesis unfolding Zzero_ext_mod[OF assms] using positive by simp
qed

lemma eqmod_Zzero_ext:
  assumes nonnegative: "0 \<le> n"
  shows "eqmod (two_p n) (Zzero_ext n x) x"
proof -
  have positive: "0 < two_p n" using nonnegative by (simp add: two_p_def)
  have forward: "eqmod (two_p n) x (x mod two_p n)"
    by (rule eqmod_mod[OF positive])
  show ?thesis unfolding Zzero_ext_mod[OF nonnegative]
    by (rule eqmod_sym[OF forward])
qed

lemma Zsign_ext_zero_ext:
  assumes "0 \<le> n"
  shows "Zsign_ext n x = Zzero_ext n x -
    (if Ztestbit x (n-1) then two_p n else 0)"
proof (cases "n = 0")
  case True
  then show ?thesis
    by (simp add: Zsign_ext_def Zzero_ext_def Ztestbit_def two_p_def)
next
  case False
  with assms have positive: "0 < n" by simp
  have successor: "Suc (nat n - 1) = nat n" using positive by simp
  have predecessor: "nat (n-1) = nat n - 1" using positive by simp
  show ?thesis
    using positive successor predecessor
    by (simp add: Zsign_ext_def Zzero_ext_def Ztestbit_def two_p_def
      signed_take_bit_eq_take_bit_minus flip: take_bit_eq_mod)
qed

lemma Zsign_ext_range:
  assumes positive: "0 < n"
  shows "- two_p (n-1) \<le> Zsign_ext n x \<and>
    Zsign_ext n x < two_p (n-1)"
proof -
  have predecessor: "nat (n-1) = nat n - 1" using positive by simp
  show ?thesis using positive predecessor
    by (simp add: Zsign_ext_def two_p_def)
qed

lemma eqmod_Zsign_ext:
  assumes nonnegative: "0 \<le> n"
  shows "eqmod (two_p n) (Zsign_ext n x) x"
proof -
  have zero_related: "eqmod (two_p n) (Zzero_ext n x) x"
    by (rule eqmod_Zzero_ext[OF nonnegative])
  show ?thesis
  proof (cases "Ztestbit x (n-1)")
    case True
    have modulus_zero: "eqmod (two_p n) (two_p n) 0"
      unfolding eqmod_def by (intro exI[of _ 1]) simp
    have "eqmod (two_p n) (Zzero_ext n x - two_p n) (x-0)"
      by (rule eqmod_sub[OF zero_related modulus_zero])
    then show ?thesis using True
      by (simp add: Zsign_ext_zero_ext[OF nonnegative])
  next
    case False
    then show ?thesis using zero_related
      by (simp add: Zsign_ext_zero_ext[OF nonnegative])
  qed
qed

fun Z_one_bits :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list" where
  "Z_one_bits 0 x i = []"
| "Z_one_bits (Suc n) x i =
    (if odd x then i # Z_one_bits n (x div 2) (i+1)
     else Z_one_bits n (x div 2) (i+1))"

fun powerserie :: "int list \<Rightarrow> int" where
  "powerserie [] = 0"
| "powerserie (i # is) = two_p i + powerserie is"

lemma Z_one_bits_powerserie_aux:
  assumes start_nonnegative: "0 \<le> start"
    and x_range: "0 \<le> x" "x < two_power_nat n"
  shows "x * two_p start = powerserie (Z_one_bits n x start)"
  using assms
proof (induction n arbitrary: x start)
  case 0
  then have "x = 0" by (simp add: two_power_nat_O)
  then show ?case by simp
next
  case (Suc n)
  let ?q = "x div 2"
  let ?r = "x mod 2"
  have q_nonnegative: "0 \<le> ?q" using Suc.prems by simp
  have decomposition: "x = 2 * ?q + ?r"
    using div_mult_mod_eq[of x 2] by (simp add: algebra_simps)
  have r_nonnegative: "0 \<le> ?r" by simp
  have doubled_bound:
      "two_power_nat (Suc n) = 2 * two_power_nat n"
    by (simp add: two_power_nat_def)
  have q_below: "?q < two_power_nat n"
  proof (rule ccontr)
    assume "\<not> ?q < two_power_nat n"
    then have "two_power_nat n \<le> ?q" by simp
    then show False using Suc.prems decomposition r_nonnegative doubled_bound
      by linarith
  qed
  have ih:
      "?q * two_p (start+1) =
       powerserie (Z_one_bits n ?q (start+1))"
    by (rule Suc.IH[OF _ q_nonnegative q_below])
      (use Suc.prems in linarith)
  have nat_start_succ: "nat (start+1) = Suc (nat start)"
    using Suc.prems by simp
  have power_step: "two_p (start+1) = 2 * two_p start"
    using Suc.prems nat_start_succ by (simp add: two_p_def power_Suc)
  show ?case
  proof (cases "odd x")
    case True
    have remainder: "?r = 1" using True by (simp add: mod_2_eq_odd)
    have bits:
        "Z_one_bits (Suc n) x start =
         start # Z_one_bits n ?q (start+1)"
      using True by simp
    have odd_decomposition: "x = 1 + 2 * ?q"
      using decomposition remainder by linarith
    have scaled_decomposition:
        "x * two_p start = two_p start + (2 * ?q) * two_p start"
    proof -
      have "x * two_p start = (1 + 2 * ?q) * two_p start"
        by (rule arg_cong[OF odd_decomposition])
      also have "... = two_p start + (2 * ?q) * two_p start"
        by (simp add: algebra_simps)
      finally show ?thesis .
    qed
    have scaled_ih:
        "(2 * ?q) * two_p start =
         powerserie (Z_one_bits n ?q (start+1))"
      using ih power_step by (simp add: algebra_simps)
    have result:
        "x * two_p start =
         two_p start + powerserie (Z_one_bits n ?q (start+1))"
      using scaled_decomposition scaled_ih by simp
    show ?thesis using bits result by simp
  next
    case False
    have remainder: "?r = 0" using False by (simp add: mod_2_eq_odd)
    have bits:
        "Z_one_bits (Suc n) x start = Z_one_bits n ?q (start+1)"
      using False by simp
    have even_decomposition: "x = 2 * ?q"
      using decomposition remainder by linarith
    have scaled_decomposition: "x * two_p start = (2 * ?q) * two_p start"
      by (rule arg_cong[OF even_decomposition])
    have scaled_ih:
        "(2 * ?q) * two_p start =
         powerserie (Z_one_bits n ?q (start+1))"
      using ih power_step by (simp add: algebra_simps)
    have result:
        "x * two_p start = powerserie (Z_one_bits n ?q (start+1))"
      using scaled_decomposition scaled_ih by simp
    show ?thesis using bits result by simp
  qed
qed

lemma Z_one_bits_powerserie:
  assumes "0 \<le> x" "x < two_power_nat n"
  shows "x = powerserie (Z_one_bits n x 0)"
  using Z_one_bits_powerserie_aux[of 0 x n] assms
  by (simp add: two_p_def)

lemma Z_one_bits_range_aux:
  assumes "j \<in> set (Z_one_bits n x start)"
  shows "start \<le> j \<and> j < start + int n"
  using assms
proof (induction n arbitrary: x start)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "odd x")
    case True
    from Suc.prems True have member:
        "j = start \<or> j \<in> set (Z_one_bits n (x div 2) (start+1))"
      by simp
    consider (head) "j = start"
      | (tail) "j \<in> set (Z_one_bits n (x div 2) (start+1))"
      using member by blast
    then show ?thesis
    proof cases
      case head
      then show ?thesis by simp
    next
      case tail
      have range:
          "start+1 \<le> j \<and> j < start+1 + int n"
        by (rule Suc.IH[OF tail])
      then show ?thesis by simp
    qed
  next
    case False
    from Suc.prems False have member:
        "j \<in> set (Z_one_bits n (x div 2) (start+1))"
      by simp
    have range: "start+1 \<le> j \<and> j < start+1 + int n"
      by (rule Suc.IH[OF member])
    then show ?thesis by simp
  qed
qed

lemma Z_one_bits_range:
  assumes "i \<in> set (Z_one_bits n x 0)"
  shows "0 \<le> i \<and> i < int n"
  using Z_one_bits_range_aux[OF assms] by simp

lemma Z_one_bits_zero: "Z_one_bits n 0 i = []"
  by (induction n arbitrary: i) simp_all

lemma Z_one_bits_two_p:
  assumes "0 \<le> x" "x < int n"
  shows "Z_one_bits n (two_p x) i = [i + x]"
  using assms
proof (induction n arbitrary: x i)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "x = 0")
    case True
    then show ?thesis by (simp add: two_p_def Z_one_bits_zero)
  next
    case False
    have x_positive: "0 < x" using Suc.prems False by simp
    have predecessor_range: "0 \<le> x - 1" "x - 1 < int n"
      using Suc.prems x_positive by auto
    have nat_positive: "0 < nat x" using x_positive by simp
    have nat_predecessor: "nat (x - 1) = nat x - 1"
      using x_positive by simp
    have nat_step: "nat x = Suc (nat (x - 1))"
      using nat_positive nat_predecessor by simp
    have power_step: "two_p x = 2 * two_p (x - 1)"
    proof -
      have source: "two_p x = (2::int) ^ nat x"
        using x_positive by (simp add: two_p_def)
      have predecessor: "two_p (x - 1) = (2::int) ^ nat (x - 1)"
        using predecessor_range(1) by (simp add: two_p_def)
      have exponent:
          "(2::int) ^ nat x = 2 ^ Suc (nat (x - 1))"
        by (rule arg_cong[OF nat_step])
      have "two_p x = (2::int) ^ nat x" by (rule source)
      also have "... = 2 ^ Suc (nat (x - 1))" by (rule exponent)
      also have "... = 2 * 2 ^ nat (x - 1)"
        by (simp only: power_Suc mult.commute)
      also have "... = 2 * two_p (x - 1)" by (simp only: predecessor)
      finally show ?thesis .
    qed
    have recursive:
        "Z_one_bits n (two_p (x - 1)) (i + 1) = [i + 1 + (x - 1)]"
      by (rule Suc.IH[OF predecessor_range])
    show ?thesis using power_step recursive x_positive
      by (simp add: mod_2_eq_odd)
  qed
qed

fun P_is_power2 :: "positive \<Rightarrow> bool" where
  "P_is_power2 xH = True"
| "P_is_power2 (xO p) = P_is_power2 p"
| "P_is_power2 (xI p) = False"

definition Z_is_power2 :: "int \<Rightarrow> int option" where
  "Z_is_power2 x = (if x \<le> 0 then None else
    (if (\<exists>i::nat. x = (2::int)^i)
     then Some (int (LEAST i. x = (2::int)^i)) else None))"

definition Zlog2 :: "int \<Rightarrow> int" where
  "Zlog2 x = (if x \<le> 0 then 0 else int (floorlog 2 (nat x)) - 1)"

lemma P_is_power2_sound:
  assumes "P_is_power2 p"
  shows "int (positive_nat p) = two_p (Zlog2 (int (positive_nat p)))"
proof -
  have existence: "\<exists>n. positive_nat p = 2 ^ n"
    using assms
  proof (induction p)
    case One
    then show ?case by (intro exI[of _ 0]) simp
  next
    case (Bit0 p)
    then obtain n where "positive_nat p = 2 ^ n" by auto
    then show ?case by (intro exI[of _ "Suc n"]) (simp add: power_Suc)
  next
    case (Bit1 p)
    then show ?case by simp
  qed
  from existence obtain n where power_value: "positive_nat p = 2 ^ n" by blast
  have positive: "0 < int (positive_nat p)" by (simp add: positive_nat_pos)
  have floorlog_one: "floorlog 2 1 = 1" by (simp add: floorlog_def)
  have floorlog: "floorlog 2 (positive_nat p) = Suc n"
    using floorlog_power[of 1 2 n] floorlog_one power_value
    by simp
  have logarithm:
      "Zlog2 (int (positive_nat p)) = int n"
    using positive floorlog by (simp add: Zlog2_def)
  show ?thesis using power_value logarithm
    by (simp add: two_p_def)
qed

lemma Z_is_power2_nonneg:
  assumes "Z_is_power2 x = Some i"
  shows "0 \<le> i"
  using assms unfolding Z_is_power2_def
  by (auto split: if_splits)

lemma Z_is_power2_sound:
  assumes "Z_is_power2 x = Some i"
  shows "x = two_p i \<and> i = Zlog2 x"
proof -
  from assms have positive: "0 < x" and exists_power:
      "\<exists>n::nat. x = (2::int)^n"
    unfolding Z_is_power2_def by (auto split: if_splits)
  from assms obtain n where
      n_def: "n = (LEAST n. x = (2::int)^n)" and i_def: "i = int n"
    unfolding Z_is_power2_def using positive exists_power
    by (auto split: if_splits)
  have xn: "x = (2::int)^n"
    unfolding n_def by (rule LeastI_ex[OF exists_power])
  have nat_x: "nat x = 2^n" using xn by simp
  have floorlog_one: "floorlog 2 1 = 1"
    by (simp add: floorlog_def)
  have floorlog: "floorlog 2 (nat x) = Suc n"
    using floorlog_power[of 1 2 n] floorlog_one
    by (simp add: nat_x)
  show ?thesis using xn i_def floorlog
    by (simp add: two_p_def Zlog2_def positive)
qed

lemma Z_is_power2_range:
  assumes "0 \<le> n" "0 \<le> x" "x < two_p n"
    and recognized: "Z_is_power2 x = Some i"
  shows "0 \<le> i \<and> i < n"
proof -
  have i_nonnegative: "0 \<le> i" by (rule Z_is_power2_nonneg[OF recognized])
  have x_value: "x = two_p i" using Z_is_power2_sound[OF recognized] by blast
  have "i < n"
  proof (rule ccontr)
    assume "\<not> i < n"
    then have "two_p n \<le> two_p i"
      using assms(1) i_nonnegative
      by (simp add: two_p_def power_increasing)
    with assms(3) x_value show False by linarith
  qed
  with i_nonnegative show ?thesis by simp
qed

lemma Z_is_power2_complete:
  assumes nonnegative: "0 \<le> i"
  shows "Z_is_power2 (two_p i) = Some i"
proof -
  have i_nat: "int (nat i) = i" using nonnegative by simp
  have power_value: "two_p i = (2::int) ^ (nat i)"
    using nonnegative by (simp add: two_p_def)
  have least: "(LEAST n. two_p i = (2::int)^n) = nat i"
  proof (rule Least_equality)
    show "two_p i = (2::int) ^ (nat i)" by (rule power_value)
    fix n
    assume "two_p i = (2::int)^n"
    with power_value have "(2::int) ^ (nat i) = (2::int)^n" by simp
    then have "nat i = n" by simp
    then show "nat i \<le> n" by simp
  qed
  have positive: "0 < two_p i"
    using nonnegative by (simp add: two_p_def)
  have exists_power: "\<exists>n::nat. two_p i = (2::int)^n"
    using power_value by blast
  show ?thesis
    unfolding Z_is_power2_def
    using positive exists_power least i_nat by simp
qed

definition Z_is_power2m1 :: "int \<Rightarrow> int option" where
  "Z_is_power2m1 x = Z_is_power2 (x+1)"

lemma Z_is_power2m1_nonneg:
  "Z_is_power2m1 x = Some i \<Longrightarrow> 0 \<le> i"
  unfolding Z_is_power2m1_def by (rule Z_is_power2_nonneg)

lemma Z_is_power2m1_sound:
  assumes "Z_is_power2m1 x = Some i"
  shows "x = two_p i - 1"
proof -
  have recognized: "Z_is_power2 (x+1) = Some i"
    using assms unfolding Z_is_power2m1_def .
  have "x + 1 = two_p i"
    using Z_is_power2_sound[OF recognized] by blast
  then show ?thesis by linarith
qed

lemma Z_is_power2m1_complete:
  assumes "0 \<le> i"
  shows "Z_is_power2m1 (two_p i - 1) = Some i"
  using Z_is_power2_complete[OF assms]
  by (simp add: Z_is_power2m1_def)

lemma Z_is_power2m1_range:
  assumes n_nonnegative: "0 \<le> n"
    and x_range: "0 \<le> x" "x < two_p n"
    and recognized: "Z_is_power2m1 x = Some i"
  shows "0 \<le> i \<and> i \<le> n"
proof -
  have i_nonnegative: "0 \<le> i"
    by (rule Z_is_power2m1_nonneg[OF recognized])
  have x_value: "x = two_p i - 1"
    by (rule Z_is_power2m1_sound[OF recognized])
  have i_le_n: "i \<le> n"
  proof (rule ccontr)
    assume "\<not> i \<le> n"
    then have exponent_less: "nat n < nat i"
      using n_nonnegative i_nonnegative by simp
    have power_less: "(2::int) ^ nat n < (2::int) ^ nat i"
      by (rule power_strict_increasing[OF exponent_less]) simp
    have "two_p n \<le> two_p i - 1"
      using power_less n_nonnegative i_nonnegative
      by (simp add: two_p_def)
    then show False using x_range x_value by linarith
  qed
  show ?thesis using i_nonnegative i_le_n by simp
qed

lemma Zshiftl_mul_two_p:
  assumes "0 \<le> n"
  shows "push_bit (nat n) x = x * two_p n"
  using assms by (simp add: push_bit_eq_mult two_p_def)

lemma Zshiftr_div_two_p:
  assumes "0 \<le> n"
  shows "drop_bit (nat n) x = x div two_p n"
  using assms by (simp add: drop_bit_eq_div two_p_def)

lemma Zquot_Zdiv:
  assumes y_positive: "0 < y"
  shows "zquot x y = (if x < 0 then (x+y-1) div y else x div y)"
proof (cases "x < 0")
  case False
  then have x_nonnegative: "0 \<le> x" by simp
  show ?thesis using False zquot_pos_pos[OF x_nonnegative y_positive] by simp
next
  case True
  let ?q = "(-x) div y"
  let ?r = "(-x) mod y"
  have r_nonnegative: "0 \<le> ?r"
    by (rule pos_mod_sign) (rule y_positive)
  have r_below: "?r < y"
    by (rule pos_mod_bound) (rule y_positive)
  have decomposition: "-x = y * ?q + ?r"
    using div_mult_mod_eq[of "-x" y] by (simp add: mult.commute)
  have shifted:
      "x+y-1 = y * (-?q) + (y-1-?r)"
    using decomposition by (simp add: algebra_simps)
  have shifted_div: "(x+y-1) div y = -?q"
    by (rule int_div_pos_eq[OF shifted])
      (use r_nonnegative r_below y_positive in linarith)+
  show ?thesis
    using True zquot_neg_pos[OF True y_positive] shifted_div by simp
qed

lemma Zdiv_shift:
  fixes x y :: int
  assumes y_positive: "0 < y"
  shows "(x+y-1) div y = x div y + (if x mod y = 0 then 0 else 1)"
proof -
  let ?q = "x div y"
  let ?r = "x mod y"
  have r_nonnegative: "0 \<le> ?r"
    by (rule pos_mod_sign) (rule y_positive)
  have r_below: "?r < y"
    by (rule pos_mod_bound) (rule y_positive)
  have decomposition: "x = y * ?q + ?r"
    using div_mult_mod_eq[of x y] by (simp add: mult.commute)
  show ?thesis
  proof (cases "?r = 0")
    case True
    have shifted: "x+y-1 = y * ?q + (y-1)"
      using decomposition True by (simp add: algebra_simps)
    have "(x+y-1) div y = ?q"
      by (rule int_div_pos_eq[OF shifted]) (use y_positive in linarith)+
    then show ?thesis using True by simp
  next
    case False
    have shifted: "x+y-1 = y * (?q+1) + (?r-1)"
      using decomposition by (simp add: algebra_simps)
    have "(x+y-1) div y = ?q+1"
      by (rule int_div_pos_eq[OF shifted])
        (use r_nonnegative r_below False in linarith)+
    then show ?thesis using False by simp
  qed
qed

definition Zsize :: "int \<Rightarrow> int" where
  "Zsize x = (if x \<le> 0 then 0 else int (floorlog 2 (nat x)))"

lemma Zsize_pos: "0 \<le> Zsize x"
  by (simp add: Zsize_def)

lemma Zsize_pos': "0 < x \<Longrightarrow> 0 < Zsize x"
proof -
  assume positive: "0 < x"
  have nat_positive: "0 < nat x" using positive by simp
  have upper: "nat x < 2 ^ floorlog 2 (nat x)"
    using floorlog_bounds[of "nat x" 2] nat_positive by simp
  have log_positive: "0 < floorlog 2 (nat x)"
  proof (rule ccontr)
    assume "\<not> 0 < floorlog 2 (nat x)"
    then have "floorlog 2 (nat x) = 0" by simp
    with upper nat_positive show False by simp
  qed
  show ?thesis using positive log_positive by (simp add: Zsize_def)
qed

lemma Zsize_shiftin:
  assumes x_positive: "0 < x"
  shows "Zsize (Zshiftin b x) = Zsize x + 1"
proof -
  have nat_x_positive: "0 < nat x" using x_positive by simp
  have shifted_positive: "0 < Zshiftin b x"
    using x_positive by (cases b) (simp_all add: Zshiftin_def)
  have doubled_log:
      "floorlog 2 (2 * nat x) = floorlog 2 (nat x) + 1"
    using floorlog_power[of "nat x" 2 1] nat_x_positive
    by (simp add: mult.commute)
  show ?thesis
  proof (cases b)
    case False
    have nat_shifted: "nat (Zshiftin b x) = 2 * nat x"
      using x_positive False by (simp add: Zshiftin_def)
    show ?thesis using x_positive shifted_positive False doubled_log nat_shifted
      by (simp add: Zsize_def)
  next
    case True
    have nat_shifted: "nat (Zshiftin b x) = 2 * nat x + 1"
      using x_positive True by (simp add: Zshiftin_def)
    have same_log:
        "floorlog 2 (2 * nat x + 1) = floorlog 2 (2 * nat x)"
      by (rule floorlog_eq_if) (use nat_x_positive in simp_all)
    show ?thesis
      using x_positive shifted_positive True doubled_log same_log nat_shifted
      by (simp add: Zsize_def)
  qed
qed

lemma Ztestbit_size_1:
  assumes x_positive: "0 < x"
  shows "Ztestbit x (Zsize x - 1)"
proof -
  let ?s = "floorlog 2 (nat x)"
  have s_nonzero: "?s \<noteq> 0"
    using x_positive by (simp add: floorlog_eq_zero_iff)
  have s_positive: "0 < ?s" using s_nonzero by simp
  let ?n = "?s - 1"
  have successor: "Suc ?n = ?s" using s_positive by simp
  have size_eq: "Zsize x = int ?s" using x_positive by (simp add: Zsize_def)
  have bounds: "2 ^ (?s - 1) \<le> nat x \<and> nat x < 2 ^ ?s"
    by (rule floorlog_bounds) (use x_positive in simp_all)
  have upper: "x < two_power_nat (Suc ?n)"
    using x_positive successor bounds by (simp add: two_power_nat_def)
  have lower: "two_power_nat ?n \<le> x"
    using bounds x_positive by (simp add: two_power_nat_def)
  have sign:
      "Ztestbit x (int ?n) = (\<not> x < two_power_nat ?n)"
    by (rule Zsign_bit[OF _ upper]) (use x_positive in simp)
  have index: "Zsize x - 1 = int ?n" using size_eq s_positive by simp
  show ?thesis using sign lower index by simp
qed

lemma Ztestbit_size_2:
  assumes x_nonnegative: "0 \<le> x"
    and above: "Zsize x \<le> i"
  shows "\<not> Ztestbit x i"
proof (cases "x = 0")
  case True
  then show ?thesis by (simp add: Ztestbit_def)
next
  case False
  with x_nonnegative have x_positive: "0 < x" by simp
  let ?s = "floorlog 2 (nat x)"
  have size_eq: "Zsize x = int ?s" using x_positive by (simp add: Zsize_def)
  have bounds: "nat x < 2 ^ ?s"
    using floorlog_bounds[of "nat x" 2] x_positive by simp
  have range: "x < two_power_nat ?s"
    using bounds x_positive by (simp add: two_power_nat_def)
  show ?thesis
    by (rule Ztestbit_above[OF x_nonnegative range])
      (use above size_eq in simp)
qed

lemma Zsize_interval_1:
  assumes "0 \<le> x"
  shows "0 \<le> x \<and> x < two_p (Zsize x)"
proof (cases "x = 0")
  case True
  then show ?thesis by (simp add: Zsize_def two_p_def)
next
  case False
  with assms have positive: "0 < x" by simp
  have bounds:
      "2 ^ (floorlog 2 (nat x) - 1) \<le> nat x \<and>
       nat x < 2 ^ floorlog 2 (nat x)"
    by (rule floorlog_bounds) (use positive in simp_all)
  show ?thesis
    using assms positive bounds
    by (simp add: Zsize_def two_p_def)
qed

lemma Zsize_interval_2:
  assumes n_nonnegative: "0 \<le> n"
    and range: "0 \<le> x" "x < two_p n"
  shows "Zsize x \<le> n"
proof (cases "x = 0")
  case True
  then show ?thesis using n_nonnegative by (simp add: Zsize_def)
next
  case False
  with range have x_positive: "0 < x" by simp
  have nat_range: "nat x < 2 ^ nat n"
    using range n_nonnegative by (simp add: two_p_def)
  have "floorlog 2 (nat x) \<le> nat n"
    by (rule floorlog_leI[OF nat_range]) simp_all
  then show ?thesis using n_nonnegative x_positive
    by (simp add: Zsize_def)
qed

lemma Zsize_monotone:
  assumes "0 \<le> x" "x \<le> y"
  shows "Zsize x \<le> Zsize y"
proof (cases "x = 0")
  case True
  then show ?thesis using assms by (simp add: Zsize_def)
next
  case False
  with assms have x_positive: "0 < x" and y_positive: "0 < y" by auto
  have nat_le: "nat x \<le> nat y" using assms by simp
  have log_le: "floorlog 2 (nat x) \<le> floorlog 2 (nat y)"
    using floorlog_mono[OF nat_le, where b=2] .
  show ?thesis using x_positive y_positive log_le
    by (simp add: Zsize_def)
qed

definition Zextract_u :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "Zextract_u x start len = Zzero_ext len (drop_bit (nat start) x)"

definition Zextract_s :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "Zextract_s x start len = Zsign_ext len (drop_bit (nat start) x)"

lemma Zextract_u_spec:
  assumes "0 \<le> start" "0 \<le> len" "0 \<le> i"
  shows "Ztestbit (Zextract_u x start len) i =
    (if i < len then Ztestbit x (start+i) else False)"
proof -
  have nat_add: "nat (start+i) = nat start + nat i"
    using assms by simp
  show ?thesis
    unfolding Zextract_u_def
    using Zzero_ext_spec[of i len "drop_bit (nat start) x"] assms nat_add
    by (simp add: Ztestbit_def bit_drop_bit_eq)
qed

lemma Zextract_s_spec:
  assumes "0 \<le> start" "0 < len" "0 \<le> i"
  shows "Ztestbit (Zextract_s x start len) i =
    Ztestbit x (start + (if i < len then i else len-1))"
proof -
  let ?j = "if i < len then i else len-1"
  have j_nonnegative: "0 \<le> ?j" using assms by auto
  have nat_add: "nat (start + ?j) = nat start + nat ?j"
    using assms j_nonnegative by simp
  show ?thesis
    unfolding Zextract_s_def
    using Zsign_ext_spec[of i len "drop_bit (nat start) x"] assms
      j_nonnegative nat_add
    by (simp add: Ztestbit_def bit_drop_bit_eq)
qed

unbundle bit_operations_syntax

definition Zinsert :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "Zinsert x y start len =
    (let mask = push_bit (nat start) (two_p len - 1) in
      (push_bit (nat start) y AND mask) OR (x AND NOT mask))"

lemma Zinsert_spec:
  assumes "0 \<le> start" "0 \<le> len" "0 \<le> i"
  shows "Ztestbit (Zinsert x y start len) i =
    (if start \<le> i \<and> i < start+len
     then Ztestbit y (i-start) else Ztestbit x i)"
proof -
  have nat_start: "int (nat start) = start" using assms by simp
  have nat_len: "int (nat len) = len" using assms by simp
  have nat_index: "int (nat i) = i" using assms by simp
  have mask_value: "two_p len - 1 = mask (nat len)"
    using assms by (simp add: two_p_def mask_eq_exp_minus_1)
  show ?thesis
  proof (cases "start \<le> i")
    case False
    have i_before: "i < start" using False by simp
    have start_not_le: "\<not> start \<le> i" using i_before by simp
    have start_positive: "0 < start" using assms i_before by linarith
    have nat_before: "nat i < nat start"
      using assms i_before start_positive by simp
    have not_start_le: "\<not> nat start \<le> nat i"
      using nat_before by (simp only: not_le)
    have expected:
        "(if start \<le> i \<and> i < start+len
          then Ztestbit y (i-start) else Ztestbit x i) = Ztestbit x i"
      using start_not_le by simp
    have bit_result: "bit (Zinsert x y start len) (nat i) = bit x (nat i)"
      using not_start_le mask_value
      by (simp add: Zinsert_def Let_def
        bit_or_int_iff bit_and_int_iff bit_not_int_iff
        bit_push_bit_iff_int bit_mask_iff)
    show ?thesis using assms expected bit_result
      by (simp add: Ztestbit_def)
  next
    case True
    note start_le = True
    have nat_difference: "nat (i-start) = nat i - nat start"
      using assms start_le by simp
    have start_nat_le: "nat start \<le> nat i" using assms start_le by simp
    have start_le_explicit: "start \<le> i"
      using assms start_nat_le by simp
    show ?thesis
    proof (cases "i < start+len")
      case True
      have difference_below: "nat i - nat start < nat len"
        using assms start_le True by simp
      have inside_explicit: "i < start+len"
        using assms start_le_explicit difference_below by simp
      have mask_bit: "bit (mask (nat len) :: int) (nat i - nat start)"
        using difference_below by (simp add: bit_mask_iff)
      have expected:
          "(if start \<le> i \<and> i < start+len
            then Ztestbit y (i-start) else Ztestbit x i) =
           Ztestbit y (i-start)"
        using start_le_explicit inside_explicit by simp
      have bit_result:
          "bit (Zinsert x y start len) (nat i) =
           bit y (nat i - nat start)"
        using start_nat_le mask_bit mask_value
        by (simp add: Zinsert_def Let_def
          bit_or_int_iff bit_and_int_iff bit_not_int_iff
          bit_push_bit_iff_int bit_mask_iff)
      show ?thesis using assms start_le_explicit expected bit_result nat_difference
        by (simp add: Ztestbit_def)
    next
      case False
      have difference_above: "nat len \<le> nat i - nat start"
        using assms start_le False by simp
      have not_inside_explicit: "\<not> i < start+len"
        using assms start_le_explicit difference_above by simp
      have no_mask_bit:
          "\<not> bit (mask (nat len) :: int) (nat i - nat start)"
        using difference_above by (simp add: bit_mask_iff)
      have expected:
          "(if start \<le> i \<and> i < start+len
            then Ztestbit y (i-start) else Ztestbit x i) = Ztestbit x i"
        using start_le_explicit not_inside_explicit by simp
      have bit_result: "bit (Zinsert x y start len) (nat i) = bit x (nat i)"
        using start_nat_le no_mask_bit mask_value
        by (simp add: Zinsert_def Let_def
          bit_or_int_iff bit_and_int_iff bit_not_int_iff
          bit_push_bit_iff_int bit_mask_iff)
      show ?thesis using assms expected bit_result
        by (simp add: Ztestbit_def)
    qed
  qed
qed

unbundle no bit_operations_syntax

end
