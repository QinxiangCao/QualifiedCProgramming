theory P055_276D_little_girl_and_maximum_xor_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

context includes bit_operations_syntax
begin

definition Pre :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre l r \<longleftrightarrow> True"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec l r out \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>)
      (\<lambda>v. \<exists>a b. (l \<le> a \<and> a \<le> b) \<and> b \<le> r \<and> v = a XOR b)
      (\<lambda>x. x) out"

definition HighestBitScan :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "HighestBitScan l r x b \<longleftrightarrow>
    x = l XOR r \<and>
    (\<forall>k. b < k \<and> k \<le> 63 \<longrightarrow> qcp_land (qcp_shiftr x k) 1 = 0)"

lemma scan_bit_value:
  fixes x b :: int
  assumes "0 \<le> b"
  shows "qcp_land (qcp_shiftr x b) 1 = (if bit x (nat b) then 1 else 0)"
  using assms
  by (simp add: qcp_shiftr_nonnegative and_one_eq bit_iff_odd
      mod_2_eq_odd)

lemma u64_high_bits:
  fixes x :: int and n :: nat
  assumes "0 \<le> x" "x < 2 ^ 64" "64 \<le> n"
  shows "\<not> bit x n"
proof -
  have "take_bit 64 x = x" using assms by (simp add: take_bit_int_eq_self_iff)
  then show ?thesis using assms(3) bit_take_bit_iff[of 64 x n] by simp
qed

lemma scan_drop_zero:
  fixes l r x b :: int
  assumes X: "0 \<le> x" "x < 2 ^ 64" and B: "0 \<le> b"
    and S: "HighestBitScan l r x b"
  shows "drop_bit (nat (b + 1)) x = 0"
proof (rule bit_eqI)
  fix n :: nat
  have Z: "\<not> bit x (nat (b+1) + n)"
  proof (cases "nat (b+1) + n < 64")
    case True
    have K: "b < int (nat (b+1) + n)" "int (nat (b+1) + n) \<le> 63"
      using B True by arith+
    have "qcp_land (qcp_shiftr x (int (nat (b+1) + n))) 1 = 0"
      using S K unfolding HighestBitScan_def by blast
    moreover have "qcp_land (qcp_shiftr x (int (nat (b+1) + n))) 1 =
      (if bit x (nat (b+1) + n) then 1 else 0)"
      using scan_bit_value[where b="int (nat (b+1) + n)" and x=x]
      by (simp only: nat_int of_nat_0_le_iff; simp)
    ultimately show ?thesis by (auto split: if_splits)
  next
    case False
    then show ?thesis by (intro u64_high_bits[OF X]) simp
  qed
  show "bit (drop_bit (nat (b + 1)) x) n = bit (0::int) n"
    using Z by (simp add: bit_drop_bit_eq)
qed

lemma lxor_u64_bound__bit_scan_transitions:
  fixes x y :: int
  assumes "0 \<le> x \<and> x < 2 ^ 64" "0 \<le> y \<and> y < 2 ^ 64"
  shows "x XOR y \<le> 2 ^ 64 - 1"
proof -
  have X: "take_bit 64 x = x" and Y: "take_bit 64 y = y"
    using assms by (simp_all add: take_bit_int_eq_self_iff)
  have "take_bit 64 (x XOR y) = x XOR y" by (simp add: X Y)
  then show ?thesis using take_bit_int_less_exp[of 64 "x XOR y"] by linarith
qed

lemma highest_bit_scan_zero_step__bit_scan_transitions:
  fixes l r x b :: int
  assumes X: "0 < x \<and> x < 2 ^ 64" and B: "0 \<le> b \<and> b \<le> 63"
    and S: "HighestBitScan l r x b"
    and Z: "qcp_land (qcp_shiftr x b) 1 = 0"
  shows "0 < b \<and> HighestBitScan l r x (b - 1)"
proof -
  have P: "0 < b"
  proof (rule ccontr)
    assume "\<not> 0 < b"
    then have E: "b = 0" using B by linarith
    have D: "drop_bit 1 x = 0" using scan_drop_zero[of x b l r] X B S E by simp
    have N: "\<not> bit x 0" using Z E by (auto simp: scan_bit_value split: if_splits)
    have "x = 0"
    proof (rule bit_eqI)
      fix n :: nat
      show "bit x n = bit (0::int) n"
      proof (cases n)
        case 0 then show ?thesis using N by simp
      next
        case (Suc m)
        have "\<not> bit (drop_bit 1 x) m" using D by simp
        then have "\<not> bit x (1 + m)" by (simp add: bit_drop_bit_eq)
        then show ?thesis using Suc by simp
      qed
    qed
    then show False using X by simp
  qed
  have "HighestBitScan l r x (b - 1)"
    unfolding HighestBitScan_def
  proof (intro conjI allI impI)
    show "x = l XOR r" using S unfolding HighestBitScan_def by blast
    fix k :: int
    assume K: "b - 1 < k \<and> k \<le> 63"
    show "qcp_land (qcp_shiftr x k) 1 = 0"
    proof (cases "k = b")
      case True then show ?thesis using Z by simp
    next
      case False
      then have "b < k" using K by linarith
      then show ?thesis using S K unfolding HighestBitScan_def by blast
    qed
  qed
  with P show ?thesis by blast
qed

lemma land_shiftr_one_bit__interval_maximum:
  fixes x b :: int
  assumes "0 \<le> b"
  shows "qcp_land (qcp_shiftr x b) 1 = of_bool (0 \<le> b \<and> bit x (nat b))"
  using scan_bit_value[OF assms, of x] assms by simp

lemma boundary_xor__interval_maximum:
  fixes c b :: int
  assumes B: "0 \<le> b"
  shows "(c * 2 ^ nat (b + 1) + 2 ^ nat b - 1) XOR
    (c * 2 ^ nat (b + 1) + 2 ^ nat b) = 2 ^ nat (b + 1) - 1"
proof -
  let ?n = "nat b"
  let ?h = "push_bit (Suc ?n) c"
  have N: "nat (b+1) = Suc ?n" using B by (simp add: nat_add_distrib)
  have A: "?h AND mask ?n = 0"
    by (rule bit_eqI) (auto simp: bit_simps)
  have C: "?h AND (2 ^ ?n) = 0"
    by (rule bit_eqI; simp only: bit_and_iff bit_push_bit_iff bit_exp_iff;
        auto simp: possible_bit_def)
  have L: "?h + mask ?n = ?h XOR mask ?n"
    by (rule disjunctive_add_eq_xor[OF A])
  have R: "?h + 2 ^ ?n = ?h XOR 2 ^ ?n"
    by (rule disjunctive_add_eq_xor[OF C])
  have E: "(?h XOR mask ?n) XOR (?h XOR 2 ^ ?n) = mask (Suc ?n)"
    by (rule bit_eqI;
        simp only: bit_xor_iff bit_push_bit_iff bit_mask_iff bit_exp_iff;
        auto simp: possible_bit_def less_Suc_eq)
  have F: "(?h + mask ?n) XOR (?h + 2 ^ ?n) = mask (Suc ?n)"
    using L R E by simp
  show ?thesis
    using F unfolding N by (simp add: push_bit_eq_mult mask_eq_exp_minus_1 algebra_simps)
qed

lemma interval_max_xor_from_scan__interval_maximum:
  fixes l r x b :: int
  assumes LR: "0 \<le> l \<and> l \<le> r"
    and X: "0 \<le> x \<and> x \<le> 18446744073709551615"
    and B: "0 \<le> b \<and> b \<le> 63"
    and S: "HighestBitScan l r x b"
    and NZ: "qcp_land (qcp_shiftr x b) 1 \<noteq> 0"
  shows "Spec l r (2 ^ nat (b+1) - 1)"
proof -
  let ?n = "nat b"
  let ?p = "(2::int) ^ ?n"
  let ?q = "(2::int) ^ Suc ?n"
  let ?c = "drop_bit (Suc ?n) l"
  have P: "0 < ?p" and Q: "0 < ?q" by simp_all
  have B0: "0 \<le> b" using B by simp
  have N: "nat (b+1) = Suc ?n" using B by (simp add: nat_add_distrib)
  have XD: "drop_bit (Suc ?n) x = 0"
    using scan_drop_zero[of x b l r] X B S by (simp add: N)
  have E: "x = l XOR r" using S unfolding HighestBitScan_def by blast
  have EQ: "drop_bit (Suc ?n) l = drop_bit (Suc ?n) r"
  proof (rule bit_eqI)
    fix n :: nat
    have "\<not> bit (drop_bit (Suc ?n) (l XOR r)) n" using XD E by simp
    then show "bit (drop_bit (Suc ?n) l) n = bit (drop_bit (Suc ?n) r) n"
      by (simp add: bit_simps)
  qed
  have XB: "bit x ?n" using NZ B by (auto simp: scan_bit_value split: if_splits)
  have DIFF: "bit l ?n \<noteq> bit r ?n" using XB E by (simp add: bit_simps)
  have DECOMP: "\<And>a::int. a div ?p = 2 * drop_bit (Suc ?n) a + of_bool (bit a ?n)"
  proof -
    fix a :: int
    have "(a div ?p) mod 2 = of_bool (bit a ?n)"
      by (simp add: bit_iff_odd mod_2_eq_odd)
    then show "a div ?p = 2 * drop_bit (Suc ?n) a + of_bool (bit a ?n)"
      using div_mult_mod_eq[of "a div ?p" 2]
      by (simp only: drop_bit_Suc; simp only: drop_bit_half;
          simp only: drop_bit_eq_div; linarith)
  qed
  have LQ: "l div ?p = 2 * ?c + of_bool (bit l ?n)" by (rule DECOMP)
  have RQ: "r div ?p = 2 * ?c + of_bool (bit r ?n)" using DECOMP[of r] EQ by simp
  have MON: "l div ?p \<le> r div ?p" using LR by (intro zdiv_mono1) auto
  have PAIR: "\<not> bit l ?n \<and> bit r ?n"
    using DIFF MON LQ RQ by (cases "bit l ?n"; cases "bit r ?n"; simp_all; linarith)
  have LB: "\<not> bit l ?n" and RB: "bit r ?n" using PAIR by auto
  have LD: "l div ?p = 2 * ?c" and RD: "r div ?p = 2 * ?c + 1"
    using LQ RQ LB RB by simp_all
  let ?a = "?c * ?q + ?p - 1"
  let ?d = "?c * ?q + ?p"
  have LA: "l \<le> ?a"
    using div_mult_mod_eq[of l ?p] pos_mod_bound[OF P, of l] LD
    by (simp only: LD power_Suc algebra_simps; linarith)
  have DR: "?d \<le> r"
    using div_mult_mod_eq[of r ?p] pos_mod_sign[OF P, of r] RD
    by (simp only: RD power_Suc algebra_simps; linarith)
  have AD: "?a \<le> ?d" by simp
  have VAL: "?a XOR ?d = ?q - 1"
    using boundary_xor__interval_maximum[OF B0, of ?c] by (simp add: N)
  have LC: "l div ?q = ?c" by (simp add: drop_bit_eq_div)
  have RC: "r div ?q = ?c" using EQ by (simp add: drop_bit_eq_div)
  have BOUND: "\<And>a d. l \<le> a \<and> a \<le> d \<Longrightarrow> d \<le> r \<Longrightarrow> a XOR d \<le> ?q - 1"
  proof -
    fix a d :: int
    assume H: "l \<le> a \<and> a \<le> d" "d \<le> r"
    have AL: "l div ?q \<le> a div ?q" using H Q by (intro zdiv_mono1) auto
    have AR: "a div ?q \<le> r div ?q" using H Q by (intro zdiv_mono1; linarith)
    have DL: "l div ?q \<le> d div ?q" using H Q by (intro zdiv_mono1; linarith)
    have DD: "d div ?q \<le> r div ?q" using H Q by (intro zdiv_mono1) auto
    have AC: "a div ?q = ?c"
      using AL AR LC RC by linarith
    have DC: "d div ?q = ?c"
      using DL DD LC RC by linarith
    have "drop_bit (Suc ?n) (a XOR d) = 0"
      by (simp only: drop_bit_xor;
          simp only: drop_bit_eq_div AC DC xor_self_eq)
    then have "take_bit (Suc ?n) (a XOR d) = a XOR d"
      by (simp only: take_bit_eq_self_iff_drop_bit_eq_0)
    then show "a XOR d \<le> ?q - 1"
      using take_bit_int_less_exp[of "Suc ?n" "a XOR d"] by linarith
  qed
  show ?thesis
    unfolding N Spec_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    apply (rule exI[where x="?q - 1"])
    apply (rule conjI)
     apply (rule conjI)
    subgoal using LA DR AD VAL
      by (intro exI[where x="?a"] exI[where x="?d"]; auto)
    subgoal using BOUND by blast
    by simp
qed

end

end
