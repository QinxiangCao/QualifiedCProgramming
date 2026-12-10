theory modular_power_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition ModularPower :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ModularPower base power_exponent modulus result \<longleftrightarrow>
    result = zpow base power_exponent mod modulus"

definition ModularPowerProgress ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ModularPowerProgress original_base original_exponent modulus current_base remaining_exponent accumulator \<longleftrightarrow>
    (accumulator * zpow current_base remaining_exponent) mod modulus =
    zpow original_base original_exponent mod modulus"

lemma pow_mod_base__loop_transitions:
  fixes x m n :: int
  assumes "m \<noteq> 0" "0 \<le> n"
  shows "zpow (x mod m) n mod m = zpow x n mod m"
  using assms by (simp add: zpow_def power_mod)

lemma modular_power_progress_odd_step__loop_transitions:
  fixes original_base original_exponent m a b r :: int
  assumes "0 < m" "0 \<le> b" "b mod 2 = 1"
    "ModularPowerProgress original_base original_exponent m a b r"
  shows "ModularPowerProgress original_base original_exponent m
    ((a * a) mod m) (b div 2) ((r * a) mod m)"
proof -
  have Q: "0 \<le> b div 2" using assms by simp
  have B: "b = 2 * (b div 2) + 1"
    using assms(3) div_mult_mod_eq[of b 2] by linarith
  have N: "nat b = 2 * nat (b div 2) + 1"
    using arg_cong[OF B, of nat] Q by simp
  have E: "a ^ nat b = a * (a * a) ^ nat (b div 2)"
    by (simp add: N power_add power_mult power2_eq_square algebra_simps)
  have T: "((r * a) mod m * zpow ((a * a) mod m) (b div 2)) mod m =
      (r * zpow a b) mod m"
  proof -
    have "((r * a) mod m * zpow ((a * a) mod m) (b div 2)) mod m =
        ((r * a) mod m * (((a * a) mod m) ^ nat (b div 2) mod m)) mod m"
      using Q by (simp add: zpow_def mod_mult_right_eq)
    also have "... = ((r * a) mod m * ((a * a) ^ nat (b div 2) mod m)) mod m"
      by (simp only: power_mod)
    also have "... = ((r * a) * (a * a) ^ nat (b div 2)) mod m"
      by (simp only: mod_mult_eq)
    also have "... = (r * zpow a b) mod m"
      using assms(2) by (simp add: zpow_def E algebra_simps)
    finally show ?thesis .
  qed
  show ?thesis using T assms(4) unfolding ModularPowerProgress_def by simp
qed

lemma modular_power_progress_even_step__loop_transitions:
  fixes original_base original_exponent m a b r :: int
  assumes "0 < m" "0 \<le> b" "b mod 2 = 0"
    "ModularPowerProgress original_base original_exponent m a b r"
  shows "ModularPowerProgress original_base original_exponent m
    ((a * a) mod m) (b div 2) r"
proof -
  have Q: "0 \<le> b div 2" using assms by simp
  have B: "b = 2 * (b div 2)"
    using assms(3) div_mult_mod_eq[of b 2] by linarith
  have N: "nat b = 2 * nat (b div 2)"
    using arg_cong[OF B, of nat] Q by simp
  have E: "a ^ nat b = (a * a) ^ nat (b div 2)"
    by (simp add: N power_mult power2_eq_square)
  have T: "(r * zpow ((a * a) mod m) (b div 2)) mod m =
      (r * zpow a b) mod m"
  proof -
    have "(r * zpow ((a * a) mod m) (b div 2)) mod m =
        (r * (((a * a) mod m) ^ nat (b div 2) mod m)) mod m"
      using Q by (simp add: zpow_def mod_mult_right_eq)
    also have "... = (r * ((a * a) ^ nat (b div 2) mod m)) mod m"
      by (simp only: power_mod)
    also have "... = (r * (a * a) ^ nat (b div 2)) mod m"
      by (simp only: mod_mult_right_eq)
    also have "... = (r * zpow a b) mod m"
      using assms(2) by (simp add: zpow_def E)
    finally show ?thesis .
  qed
  show ?thesis using T assms(4) unfolding ModularPowerProgress_def by simp
qed

lemma modular_residue_int:
  fixes a modulus :: int
  assumes "1 \<le> modulus \<and> modulus \<le> 100000"
  shows "signed_last_nbits (zrem a modulus) 32 = zrem a modulus"
proof -
  have M: "0 < modulus" using assms by linarith
  have B: "0 \<le> abs a mod modulus" "abs a mod modulus < modulus"
    using M by simp_all
  have R: "-modulus < zrem a modulus \<and> zrem a modulus < modulus"
    using B M unfolding zrem_def signed_modulo_int_def
    by (auto simp: sgn_if abs_of_pos split: if_splits; linarith)
  have "-2147483648 \<le> zrem a modulus \<and> zrem a modulus \<le> 2147483647"
    using R assms by linarith
  then show ?thesis using signed_last_nbits_eq[of 32 "zrem a modulus"]
    by (simp add: pow2_def zpow_def)
qed

end
