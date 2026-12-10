theory P024_1102C_doors_breaking_and_repairing_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

definition WeakDoorCount :: "int \<Rightarrow> int list \<Rightarrow> int" where
  "WeakDoorCount x a = Finite_Operations.set_card
    (finite_Z_range' 0 (Zlength a) (\<lambda>i. Znth i a 0 \<le> x))
    (\<lambda>i. 0 \<le> i \<and> i < Zlength a \<and> Znth i a 0 \<le> x)"

definition Pre :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "Pre x y a = True"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec x y a out = (out = (if y < x then Zlength a else (WeakDoorCount x a + 1) div 2))"

lemma set_card_empty__count_transitions:
  fixes P :: "'a \<Rightarrow> bool" and enum :: "'a list"
  assumes F: "Finite P enum" and H: "\<forall>x. \<not> P x"
  shows "Finite_Operations.set_card enum P = 0"
  unfolding Finite_Operations.set_card_def
  using Finite.set_sum_equation[OF F, of "\<lambda>_. 1"] H by simp

lemma set_card_iff__count_transitions:
  fixes P Q :: "'a \<Rightarrow> bool" and enumP enumQ :: "'a list"
  assumes FP: "Finite P enumP" and FQ: "Finite Q enumQ"
    and H: "\<forall>x. P x \<longleftrightarrow> Q x"
  shows "Finite_Operations.set_card enumP P = Finite_Operations.set_card enumQ Q"
  unfolding Finite_Operations.set_card_def
  using Finite.set_sum_equation[OF FP, of "\<lambda>_. 1"]
    Finite.set_sum_equation[OF FQ, of "\<lambda>_. 1"] H by simp

lemma set_card_Z_as_sum__count_transitions:
  fixes low high :: int and P :: "int \<Rightarrow> bool"
  shows "Finite_Operations.set_card (finite_Z_range' low high P)
      (\<lambda>z. low \<le> z \<and> z < high \<and> P z) =
    Finite_Operations.sum (finite_Z_range low high)
      (\<lambda>z. low \<le> z \<and> z < high)
      (\<lambda>z. if prop_dec (P z) then 1 else 0)"
proof -
  have H: "foldr (\<lambda>_. (+) (1::int)) (filter P zs) 0 =
    foldr (\<lambda>z. (+) (if P z then 1 else 0)) zs 0" for zs :: "int list"
    by (induction zs) (auto split: if_splits)
  show ?thesis unfolding Finite_Operations.set_card_def Finite_Operations.sum_def
    finite_Z_range'_def finite_Z_range_def prop_dec_def
    by (simp add: H)
qed

context includes sumlib_range_syntax begin

lemma set_card_Z_extend_true__count_transitions:
  fixes low high :: int and P :: "int \<Rightarrow> bool"
  assumes "low \<le> high" "P high"
  shows "Finite_Operations.set_card (finite_Z_range' low (high+1) P)
      (\<lambda>z. low \<le> z \<and> z < high+1 \<and> P z) =
    Finite_Operations.set_card (finite_Z_range' low high P)
      (\<lambda>z. low \<le> z \<and> z < high \<and> P z) + 1"
  unfolding set_card_Z_as_sum__count_transitions
  using sum_Z_range_extend_right[OF assms(1), of "\<lambda>z. if prop_dec (P z) then 1 else 0"]
    assms(2) by (simp add: prop_dec_def)

lemma set_card_Z_extend_false__count_transitions:
  fixes low high :: int and P :: "int \<Rightarrow> bool"
  assumes "low \<le> high" "\<not> P high"
  shows "Finite_Operations.set_card (finite_Z_range' low (high+1) P)
      (\<lambda>z. low \<le> z \<and> z < high+1 \<and> P z) =
    Finite_Operations.set_card (finite_Z_range' low high P)
      (\<lambda>z. low \<le> z \<and> z < high \<and> P z)"
  unfolding set_card_Z_as_sum__count_transitions
  using sum_Z_range_extend_right[OF assms(1), of "\<lambda>z. if prop_dec (P z) then 1 else 0"]
    assms(2) by (simp add: prop_dec_def)

end

lemma weak_door_count_empty__count_transitions:
  "WeakDoorCount x (sublist 0 0 a) = 0"
  unfolding WeakDoorCount_def
  by (rule set_card_empty__count_transitions[OF finite_Z_range'_valid]) (simp add: sublist_def)

lemma weak_door_count_sublist_succ_le__count_transitions:
  assumes I: "0 \<le> i \<and> i < Zlength a" and H: "Znth i a 0 \<le> x"
  shows "WeakDoorCount x (sublist 0 (i+1) a) = WeakDoorCount x (sublist 0 i a) + 1"
proof -
  have L: "Zlength (sublist 0 i a) = i" "Zlength (sublist 0 (i+1) a) = i+1"
    using I by (intro Zlength_sublist0; linarith)+
  have E: "\<And>j. 0 \<le> j \<and> j < i+1 \<Longrightarrow> Znth j (sublist 0 (i+1) a) 0 = Znth j a 0"
    by (simp add: Znth_sublist0)
  have F: "\<And>j. 0 \<le> j \<and> j < i \<Longrightarrow> Znth j (sublist 0 i a) 0 = Znth j a 0"
    by (simp add: Znth_sublist0)
  have S: "WeakDoorCount x (sublist 0 (i+1) a) =
    Finite_Operations.set_card (finite_Z_range' 0 (i+1) (\<lambda>z. Znth z a 0 \<le> x))
      (\<lambda>z. 0 \<le> z \<and> z < i+1 \<and> Znth z a 0 \<le> x)"
    unfolding WeakDoorCount_def L
    by (rule set_card_iff__count_transitions[OF finite_Z_range'_valid finite_Z_range'_valid]) (auto simp: E)
  have T: "WeakDoorCount x (sublist 0 i a) =
    Finite_Operations.set_card (finite_Z_range' 0 i (\<lambda>z. Znth z a 0 \<le> x))
      (\<lambda>z. 0 \<le> z \<and> z < i \<and> Znth z a 0 \<le> x)"
    unfolding WeakDoorCount_def L
    by (rule set_card_iff__count_transitions[OF finite_Z_range'_valid finite_Z_range'_valid]) (auto simp: F)
  show ?thesis unfolding S T
    by (rule set_card_Z_extend_true__count_transitions) (use I H in auto)
qed

lemma weak_door_count_sublist_succ_gt__count_transitions:
  assumes I: "0 \<le> i \<and> i < Zlength a" and H: "Znth i a 0 > x"
  shows "WeakDoorCount x (sublist 0 (i+1) a) = WeakDoorCount x (sublist 0 i a)"
proof -
  have L: "Zlength (sublist 0 i a) = i" "Zlength (sublist 0 (i+1) a) = i+1"
    using I by (intro Zlength_sublist0; linarith)+
  have E: "\<And>j. 0 \<le> j \<and> j < i+1 \<Longrightarrow> Znth j (sublist 0 (i+1) a) 0 = Znth j a 0"
    by (simp add: Znth_sublist0)
  have F: "\<And>j. 0 \<le> j \<and> j < i \<Longrightarrow> Znth j (sublist 0 i a) 0 = Znth j a 0"
    by (simp add: Znth_sublist0)
  have S: "WeakDoorCount x (sublist 0 (i+1) a) =
    Finite_Operations.set_card (finite_Z_range' 0 (i+1) (\<lambda>z. Znth z a 0 \<le> x))
      (\<lambda>z. 0 \<le> z \<and> z < i+1 \<and> Znth z a 0 \<le> x)"
    unfolding WeakDoorCount_def L
    by (rule set_card_iff__count_transitions[OF finite_Z_range'_valid finite_Z_range'_valid]) (auto simp: E)
  have T: "WeakDoorCount x (sublist 0 i a) =
    Finite_Operations.set_card (finite_Z_range' 0 i (\<lambda>z. Znth z a 0 \<le> x))
      (\<lambda>z. 0 \<le> z \<and> z < i \<and> Znth z a 0 \<le> x)"
    unfolding WeakDoorCount_def L
    by (rule set_card_iff__count_transitions[OF finite_Z_range'_valid finite_Z_range'_valid]) (auto simp: F)
  show ?thesis unfolding S T
    by (rule set_card_Z_extend_false__count_transitions) (use I H in auto)
qed

lemma weak_door_count_sublist_full__return_specs:
  "WeakDoorCount x (sublist 0 (Zlength a) a) = WeakDoorCount x a"
  by (simp add: sublist_self)

end
