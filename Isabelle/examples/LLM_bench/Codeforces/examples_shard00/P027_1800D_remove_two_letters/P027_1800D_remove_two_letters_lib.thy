theory P027_1800D_remove_two_letters_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

unbundle sumlib_range_syntax

definition ObtainedByRemovingTwo :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "ObtainedByRemovingTwo s result \<longleftrightarrow>
    (\<exists>i. 0 \<le> i \<and> i < Zlength s - 1 \<and>
      result = sublist 0 i s @ sublist (i+2) (Zlength s) s)"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre s \<longleftrightarrow> (3 \<le> Zlength s \<and> Zlength s \<le> 200000) \<and>
    list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) s"

definition finite_lowercase :: "int list" where
  "finite_lowercase = finite_Z_range 97 123"

lemma finite_lowercase_valid:
  "Finite (\<lambda>c::int. 97 \<le> c \<and> c < 123) finite_lowercase"
  unfolding finite_lowercase_def by (rule finite_Z_range_valid)

definition finite_result_string :: "int \<Rightarrow> int list list" where
  "finite_result_string nsize = Finite_Operations.Finite_bounded_lists
    finite_lowercase nsize (\<lambda>c. 97 \<le> c \<and> c < 123)"

lemma finite_result_string_valid:
  fixes nsize :: int
  shows "Finite (\<lambda>result. Zlength result = nsize \<and>
    list_all (\<lambda>c::int. 97 \<le> c \<and> c < 123) result) (finite_result_string nsize)"
  unfolding finite_result_string_def
  by (rule Finite_bounded_lists_valid[OF finite_lowercase_valid])

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec s out \<longleftrightarrow> out = Finite_Operations.set_card
    (Finite_Operations.Finite_subset (finite_result_string (Zlength s-2))
      (\<lambda>result. Zlength result = Zlength s-2 \<and>
        list_all (\<lambda>c. 97 \<le> c \<and> c < 123) result)
      (ObtainedByRemovingTwo s))
    (\<lambda>result. (Zlength result = Zlength s-2 \<and>
      list_all (\<lambda>c. 97 \<le> c \<and> c < 123) result) \<and>
      ObtainedByRemovingTwo s result)"

definition EqualGapTwoCount :: "int list \<Rightarrow> int \<Rightarrow> int" where
  "EqualGapTwoCount s upto_index = Finite_Operations.set_card
    (finite_Z_range' 0 upto_index (\<lambda>i. Znth i s 0 = Znth (i+2) s 0))
    (\<lambda>i. 0 \<le> i \<and> i < upto_index \<and> Znth i s 0 = Znth (i+2) s 0)"

text \<open>Finite instances retain their explicit enumeration data. Source proof fields
  are represented by validity theorems. HOL carrier types are nonempty; proofs
  of propositions are erased, while enumeration arguments remain independent.\<close>

lemma set_card_HOL_equation:
  assumes F: "Finite P FP"
  shows "Finite_Operations.set_card FP P = int (card {x. P x})"
  unfolding Finite_Operations.set_card_def
  using Finite.set_sum_equation[OF F, where f="\<lambda>_. 1"] by simp

lemma result_instance_valid:
  "Finite (\<lambda>result. (Zlength result = Zlength s-2 \<and>
      list_all (\<lambda>c. 97 \<le> c \<and> c < 123) result) \<and>
      ObtainedByRemovingTwo s result)
    (Finite_Operations.Finite_subset (finite_result_string (Zlength s-2))
      (\<lambda>result. Zlength result = Zlength s-2 \<and>
        list_all (\<lambda>c. 97 \<le> c \<and> c < 123) result)
      (ObtainedByRemovingTwo s))"
  by (rule Finite_subset_valid[OF finite_result_string_valid])

lemma set_card_Z_as_sum__gap_count_transitions:
  "Finite_Operations.set_card (finite_Z_range' low high P)
    (\<lambda>i. low \<le> i \<and> i < high \<and> P i) =
    (ZSUM i = low ..< high. if prop_dec (P i) then 1 else 0)"
proof -
  have H: "foldr (\<lambda>_ acc::int. 1+acc) (filter P xs) 0 =
    foldr (\<lambda>i acc. (if P i then 1 else 0)+acc) xs 0" for xs
    by (induction xs) auto
  show ?thesis
    by (simp add: Finite_Operations.set_card_def Finite_Operations.sum_def
      finite_Z_range'_def finite_Z_range_def prop_dec_def H)
qed

lemma EqualGapTwoCount_bounds__gap_count_transitions:
  fixes upto :: int
  shows "0 \<le> upto \<Longrightarrow> 0 \<le> EqualGapTwoCount s upto \<and> EqualGapTwoCount s upto \<le> upto"
  unfolding EqualGapTwoCount_def set_card_Z_as_sum__gap_count_transitions
  using sum_Z_range_bounds[where low=0 and high=upto and lb=0 and ub=1
    and f="\<lambda>i. if prop_dec (Znth i s 0 = Znth (i+2) s 0) then 1 else 0"]
  by auto

lemma EqualGapTwoCount_step_eq__gap_count_transitions:
  assumes N: "0 \<le> i" and E: "Znth i s 0 = Znth (i+2) s 0"
  shows "EqualGapTwoCount s (i+1) = EqualGapTwoCount s i + 1"
  unfolding EqualGapTwoCount_def set_card_Z_as_sum__gap_count_transitions
  using sum_Z_range_extend_right[OF N, where
    f="\<lambda>i. if prop_dec (Znth i s 0 = Znth (i+2) s 0) then 1 else 0"]
  by (simp only: prop_dec_def if_P[OF E])

lemma EqualGapTwoCount_step_neq__gap_count_transitions:
  assumes N: "0 \<le> i" and E: "Znth i s 0 \<noteq> Znth (i+2) s 0"
  shows "EqualGapTwoCount s (i+1) = EqualGapTwoCount s i"
  unfolding EqualGapTwoCount_def set_card_Z_as_sum__gap_count_transitions
  using sum_Z_range_extend_right[OF N, where
    f="\<lambda>i. if prop_dec (Znth i s 0 = Znth (i+2) s 0) then 1 else 0"]
  by (simp only: prop_dec_def if_not_P[OF E] add_0_right)

lemma Znth_app_left__gap_count_transitions:
  fixes default :: "'a" and left right :: "'a list"
  shows "0 \<le> i \<and> i < Zlength left \<Longrightarrow>
    Znth i (left @ right) default = Znth i left default"
  by (auto intro: app_Znth1)

lemma Forall_Znth_intro__final_cardinality:
  fixes P :: "'a \<Rightarrow> bool"
  shows "(\<And>i. 0 \<le> i \<and> i < Zlength l \<Longrightarrow> P (Znth i l d)) \<Longrightarrow> list_all P l"
proof -
  assume H: "\<And>i. 0 \<le> i \<and> i < Zlength l \<Longrightarrow> P (Znth i l d)"
  have "P (l ! n)" if "n < length l" for n
    using H[of "int n"] that by (simp add: Znth_def)
  then show ?thesis by (simp add: list_all_length)
qed

lemma removal_at_Zlength__final_cardinality:
  fixes s :: "int list"
  assumes I: "0 \<le> i \<and> i < Zlength s-1"
  shows "
    Zlength (sublist 0 i s @ sublist (i+2) (Zlength s) s) = Zlength s-2"
proof -
  have A: "Zlength (sublist 0 i s) = i-0"
    by (rule Zlength_sublist) (use I in linarith)+
  have B: "Zlength (sublist (i+2) (Zlength s) s) = Zlength s-(i+2)"
    by (rule Zlength_sublist) (use I in linarith)+
  show ?thesis by (simp only: Zlength_app A B; linarith)
qed

lemma removal_at_Znth__final_cardinality:
  fixes s :: "int list"
  assumes I: "0 \<le> i \<and> i < Zlength s-1" and K: "0 \<le> k \<and> k < Zlength s-2"
  shows "Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 =
    (if k < i then Znth k s 0 else Znth (k+2) s 0)"
proof (cases "k < i")
  case True
  have L: "Zlength (sublist 0 i s) = i"
    by (rule Zlength_sublist0) (use I in linarith)+
  have A: "Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 = Znth k (sublist 0 i s) 0"
    by (rule app_Znth1) (use I K True L in linarith)+
  have B: "Znth k (sublist 0 i s) 0 = Znth k s 0"
    by (rule Znth_sublist0) (use K True in linarith)+
  show ?thesis using True A B by simp
next
  case False
  have L: "Zlength (sublist 0 i s) = i"
    by (rule Zlength_sublist0) (use I in linarith)+
  have A: "Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 =
    Znth (k-i) (sublist (i+2) (Zlength s) s) 0"
    using app_Znth2[where i=k and xs="sublist 0 i s" and ys="sublist (i+2) (Zlength s) s" and d=0]
      I K False L by auto
  have B: "Znth (k-i) (sublist (i+2) (Zlength s) s) 0 = Znth (k+2) s 0"
    using Znth_sublist[where lo="i+2" and hi="Zlength s" and xs=s and i="k-i" and d=0]
      I K False by (auto simp: algebra_simps; linarith)
  show ?thesis using False A B by simp
qed

lemma removal_at_preserves_lowercase__final_cardinality:
  fixes s :: "int list"
  assumes I: "0 \<le> i \<and> i < Zlength s-1"
    and H: "list_all (\<lambda>c. 97 \<le> c \<and> c < 123) s"
  shows "Zlength (sublist 0 i s @ sublist (i+2) (Zlength s) s) = Zlength s-2 \<and>
    list_all (\<lambda>c. 97 \<le> c \<and> c < 123)
      (sublist 0 i s @ sublist (i+2) (Zlength s) s)"
proof
  show L: "Zlength (sublist 0 i s @ sublist (i+2) (Zlength s) s) = Zlength s-2"
    by (rule removal_at_Zlength__final_cardinality[OF I])
  show "list_all (\<lambda>c. 97 \<le> c \<and> c < 123)
      (sublist 0 i s @ sublist (i+2) (Zlength s) s)"
  proof (rule Forall_Znth_intro__final_cardinality[where d=0])
    fix k assume K: "0 \<le> k \<and> k < Zlength (sublist 0 i s @ sublist (i+2) (Zlength s) s)"
    have K': "0 \<le> k \<and> k < Zlength s-2" using K L by simp
    show "97 \<le> Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 \<and>
      Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 < 123"
      unfolding removal_at_Znth__final_cardinality[OF I K']
      using Forall_Znth_Zlength[OF H, where i=k and d=0]
        Forall_Znth_Zlength[OF H, where i="k+2" and d=0] I K' by (auto; linarith)
  qed
qed

lemma removal_at_collision_iff_chain__final_cardinality:
  fixes s :: "int list"
  assumes I: "0 \<le> i \<and> i < Zlength s-1" and J: "0 \<le> j \<and> j < Zlength s-1" and IJ: "i < j"
  shows "(sublist 0 i s @ sublist (i+2) (Zlength s) s =
      sublist 0 j s @ sublist (j+2) (Zlength s) s) \<longleftrightarrow>
    (\<forall>k. i \<le> k \<and> k < j \<longrightarrow> Znth k s 0 = Znth (k+2) s 0)"
proof
  assume E: "sublist 0 i s @ sublist (i+2) (Zlength s) s = sublist 0 j s @ sublist (j+2) (Zlength s) s"
  show "\<forall>k. i \<le> k \<and> k < j \<longrightarrow> Znth k s 0 = Znth (k+2) s 0"
  proof (intro allI impI)
    fix k assume K: "i \<le> k \<and> k < j"
    have B: "0 \<le> k \<and> k < Zlength s-2" using I J K by linarith
    have "Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 =
      Znth k (sublist 0 j s @ sublist (j+2) (Zlength s) s) 0" using E by simp
    then show "Znth k s 0 = Znth (k+2) s 0"
      unfolding removal_at_Znth__final_cardinality[OF I B]
        removal_at_Znth__final_cardinality[OF J B] using K by auto
  qed
next
  assume H: "\<forall>k. i \<le> k \<and> k < j \<longrightarrow> Znth k s 0 = Znth (k+2) s 0"
  show "sublist 0 i s @ sublist (i+2) (Zlength s) s = sublist 0 j s @ sublist (j+2) (Zlength s) s"
  proof (rule list_eq_ext[where d=0, THEN iffD2], intro conjI)
    show "Zlength (sublist 0 i s @ sublist (i+2) (Zlength s) s) =
      Zlength (sublist 0 j s @ sublist (j+2) (Zlength s) s)"
      by (simp only: removal_at_Zlength__final_cardinality[OF I] removal_at_Zlength__final_cardinality[OF J])
    show "\<forall>k. 0 \<le> k \<and> k < Zlength (sublist 0 i s @ sublist (i+2) (Zlength s) s) \<longrightarrow>
      Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 =
      Znth k (sublist 0 j s @ sublist (j+2) (Zlength s) s) 0"
    proof (intro allI impI)
      fix k assume K: "0 \<le> k \<and> k < Zlength (sublist 0 i s @ sublist (i+2) (Zlength s) s)"
      have B: "0 \<le> k \<and> k < Zlength s-2" using K removal_at_Zlength__final_cardinality[OF I] by simp
      show "Znth k (sublist 0 i s @ sublist (i+2) (Zlength s) s) 0 =
        Znth k (sublist 0 j s @ sublist (j+2) (Zlength s) s) 0"
        unfolding removal_at_Znth__final_cardinality[OF I B] removal_at_Znth__final_cardinality[OF J B]
        using H IJ by (auto split: if_splits; linarith)
    qed
  qed
qed

lemma removal_representative_exists__final_cardinality:
  fixes s :: "int list"
  assumes I: "0 \<le> i \<and> i < Zlength s-1"
  shows "\<exists>r. (0 \<le> r \<and> r < Zlength s-1 \<and>
      (r=0 \<or> Znth (r-1) s 0 \<noteq> Znth (r+1) s 0)) \<and> r \<le> i \<and>
    sublist 0 r s @ sublist (r+2) (Zlength s) s = sublist 0 i s @ sublist (i+2) (Zlength s) s"
proof -
  have H: "\<And>i. 0 \<le> i \<Longrightarrow> i < Zlength s-1 \<Longrightarrow>
    \<exists>r. (0 \<le> r \<and> r < Zlength s-1 \<and>
      (r=0 \<or> Znth (r-1) s 0 \<noteq> Znth (r+1) s 0)) \<and> r \<le> i \<and>
    sublist 0 r s @ sublist (r+2) (Zlength s) s = sublist 0 i s @ sublist (i+2) (Zlength s) s"
  proof -
    fix i :: int assume N: "0 \<le> i"
    show "i < Zlength s-1 \<Longrightarrow> \<exists>r. (0 \<le> r \<and> r < Zlength s-1 \<and>
      (r=0 \<or> Znth (r-1) s 0 \<noteq> Znth (r+1) s 0)) \<and> r \<le> i \<and>
      sublist 0 r s @ sublist (r+2) (Zlength s) s = sublist 0 i s @ sublist (i+2) (Zlength s) s"
      using N
    proof (induction i rule: int_ge_induct)
      case base then show ?case by (intro exI[where x=0]) auto
    next
      case (step i)
      show ?case
      proof (cases "Znth i s 0 = Znth (i+2) s 0")
        case False
        show ?thesis using step.hyps step.prems False
          by (intro exI[where x="i+1"]) (auto simp: algebra_simps)
      next
        case True
        have LI: "i < Zlength s-1" using step.prems by linarith
        obtain r where R: "0 \<le> r \<and> r < Zlength s-1 \<and>
          (r=0 \<or> Znth (r-1) s 0 \<noteq> Znth (r+1) s 0)" and RI: "r \<le> i"
          and E: "sublist 0 r s @ sublist (r+2) (Zlength s) s = sublist 0 i s @ sublist (i+2) (Zlength s) s"
          using step.IH LI by auto
        have I0: "0 \<le> i \<and> i < Zlength s-1" using step.hyps step.prems by linarith
        have I1: "0 \<le> i+1 \<and> i+1 < Zlength s-1" using step.hyps step.prems by linarith
        have II: "i < i+1" by linarith
        have C: "sublist 0 i s @ sublist (i+2) (Zlength s) s =
          sublist 0 (i+1) s @ sublist (i+1+2) (Zlength s) s"
        proof (rule iffD2[OF removal_at_collision_iff_chain__final_cardinality[OF I0 I1 II]], intro allI impI)
          fix k assume K: "i \<le> k \<and> k < i+1"
          have "k=i" using K by linarith
          then show "Znth k s 0 = Znth (k+2) s 0" using True by simp
        qed
        show ?thesis using R RI E C by (intro exI[where x=r]) (auto simp: algebra_simps)
      qed
    qed
  qed
  show ?thesis using H I by auto
qed

lemma removal_representative_injective__final_cardinality:
  fixes s :: "int list"
  assumes I: "0 \<le> i \<and> i < Zlength s-1 \<and> (i=0 \<or> Znth (i-1) s 0 \<noteq> Znth (i+1) s 0)"
    and J: "0 \<le> j \<and> j < Zlength s-1 \<and> (j=0 \<or> Znth (j-1) s 0 \<noteq> Znth (j+1) s 0)"
    and E: "sublist 0 i s @ sublist (i+2) (Zlength s) s = sublist 0 j s @ sublist (j+2) (Zlength s) s"
  shows "i=j"
proof -
  have B: "0 \<le> i \<and> i < Zlength s-1" "0 \<le> j \<and> j < Zlength s-1" using I J by auto
  have C: "\<And>i j. 0 \<le> i \<and> i < Zlength s-1 \<Longrightarrow>
    0 \<le> j \<and> j < Zlength s-1 \<Longrightarrow> i < j \<Longrightarrow>
    j=0 \<or> Znth (j-1) s 0 \<noteq> Znth (j+1) s 0 \<Longrightarrow>
    sublist 0 i s @ sublist (i+2) (Zlength s) s = sublist 0 j s @ sublist (j+2) (Zlength s) s \<Longrightarrow> False"
  proof -
    fix i j assume A: "0 \<le> i \<and> i < Zlength s-1" "0 \<le> j \<and> j < Zlength s-1" "i < j"
      "j=0 \<or> Znth (j-1) s 0 \<noteq> Znth (j+1) s 0"
      "sublist 0 i s @ sublist (i+2) (Zlength s) s = sublist 0 j s @ sublist (j+2) (Zlength s) s"
    have CH: "\<forall>k. i \<le> k \<and> k < j \<longrightarrow> Znth k s 0 = Znth (k+2) s 0"
      using removal_at_collision_iff_chain__final_cardinality[OF A(1-3)] A(5) by (rule iffD1)
    have K: "i \<le> j-1 \<and> j-1 < j" using A(3) by linarith
    have H: "Znth (j-1) s 0 = Znth (j+1) s 0" using CH K by (auto simp: algebra_simps)
    show False using A H by (auto; linarith)
  qed
  show ?thesis using C[OF B(1) B(2)] C[OF B(2) B(1)] I J E
    by (cases "i<j"; cases "j<i"; auto; linarith)
qed

lemma set_card_bijection__final_cardinality:
  fixes P :: "'a \<Rightarrow> bool" and Q :: "'b \<Rightarrow> bool" and f :: "'a \<Rightarrow> 'b"
    and FP :: "'a list" and FQ :: "'b list"
  assumes FP: "Finite P FP" and FQ: "Finite Q FQ"
    and MAP: "\<And>x. P x \<Longrightarrow> Q (f x)"
    and SURJ: "\<And>y. Q y \<Longrightarrow> \<exists>x. P x \<and> f x=y"
    and INJ: "\<And>x y. P x \<Longrightarrow> P y \<Longrightarrow> f x=f y \<Longrightarrow> x=y"
  shows "Finite_Operations.set_card FP P = Finite_Operations.set_card FQ Q"
proof -
  have E: "f ` {x. P x} = {y. Q y}" using MAP SURJ by auto
  have I: "inj_on f {x. P x}" using INJ by (auto simp: inj_on_def)
  have "card {x. P x} = card {y. Q y}" using card_image[OF I] E by simp
  then show ?thesis using set_card_HOL_equation[OF FP] set_card_HOL_equation[OF FQ] by simp
qed

lemma set_card_Z_as_sum__final_cardinality:
  "Finite_Operations.set_card (finite_Z_range' low high P)
    (\<lambda>i. low \<le> i \<and> i < high \<and> P i) =
    (ZSUM i = low ..< high. if prop_dec (P i) then 1 else 0)"
  by (rule set_card_Z_as_sum__gap_count_transitions)

lemma removal_representative_count__final_cardinality:
  fixes s :: "int list"
  assumes L: "3 \<le> Zlength s"
  shows "Finite_Operations.set_card
    (finite_Z_range' 0 (Zlength s-1) (\<lambda>i. i=0 \<or> Znth (i-1) s 0 \<noteq> Znth (i+1) s 0))
    (\<lambda>i. 0 \<le> i \<and> i < Zlength s-1 \<and> (i=0 \<or> Znth (i-1) s 0 \<noteq> Znth (i+1) s 0)) =
    (Zlength s-1) - EqualGapTwoCount s (Zlength s-2)"
proof -
  let ?F = "\<lambda>z. if prop_dec (z=0 \<or> Znth (z-1) s 0 \<noteq> Znth (z+1) s 0) then (1::int) else 0"
  let ?G = "\<lambda>z. if prop_dec (Znth z s 0 = Znth (z+2) s 0) then (1::int) else 0"
  have C: "(ZSUM z = 0 ..< Zlength s-1. ?F z) = 1 + (ZSUM z = 1 ..< Zlength s-1. ?F z)"
  proof -
    have N: "0 < Zlength s-1" using L by linarith
    have R: "(ZSUM z = 0 ..< Zlength s-1. ?F z) = ?F 0 + (ZSUM z = 0+1 ..< Zlength s-1. ?F z)"
      by (rule sum_Z_range_cons[OF N])
    show ?thesis using R by (simp only: prop_dec_def HOL.simp_thms if_True add_0_left)
  qed
  have S: "(ZSUM z = 1 ..< Zlength s-1. ?F z) = (ZSUM z = 0 ..< Zlength s-2. ?F (z+1))"
    using sum_Z_range_shift_1[where low=0 and high="Zlength s-2" and f="?F"] by (simp add: algebra_simps)
  have P: "(ZSUM z = 0 ..< Zlength s-2. ?F (z+1)) = (ZSUM z = 0 ..< Zlength s-2. 1-?G z)"
    by (rule sum_Z_range_ext) (auto simp: prop_dec_def algebra_simps; linarith)
  have NN: "0 \<le> Zlength s-2" using L by linarith
  have D: "(ZSUM z = 0 ..< Zlength s-2. 1-?G z) =
    (Zlength s-2) - (ZSUM z = 0 ..< Zlength s-2. ?G z)"
    by (subst sum_Z_range_sub; subst sum_Z_range_const[OF NN]; simp)
  show ?thesis unfolding EqualGapTwoCount_def set_card_Z_as_sum__final_cardinality
    using C S P D by linarith
qed

lemma remove_two_spec_count__final_cardinality:
  fixes s :: "int list"
  assumes L: "3 \<le> Zlength s" and H: "list_all (\<lambda>c. 97 \<le> c \<and> c \<le> 122) s"
  shows "Spec s ((Zlength s-1) - EqualGapTwoCount s (Zlength s-2))"
proof -
  let ?P = "\<lambda>i. 0 \<le> i \<and> i < Zlength s-1 \<and> (i=0 \<or> Znth (i-1) s 0 \<noteq> Znth (i+1) s 0)"
  let ?Q = "\<lambda>result. (Zlength result = Zlength s-2 \<and>
    list_all (\<lambda>c. 97 \<le> c \<and> c < 123) result) \<and> ObtainedByRemovingTwo s result"
  let ?f = "\<lambda>i. sublist 0 i s @ sublist (i+2) (Zlength s) s"
  have LOWER: "list_all (\<lambda>c. 97 \<le> c \<and> c < 123) s" using H by (auto simp: list_all_iff)
  have B: "Finite_Operations.set_card
      (finite_Z_range' 0 (Zlength s-1) (\<lambda>i. i=0 \<or> Znth (i-1) s 0 \<noteq> Znth (i+1) s 0)) ?P =
    Finite_Operations.set_card
      (Finite_Operations.Finite_subset (finite_result_string (Zlength s-2))
        (\<lambda>result. Zlength result = Zlength s-2 \<and> list_all (\<lambda>c. 97 \<le> c \<and> c < 123) result)
        (ObtainedByRemovingTwo s)) ?Q"
  proof (rule set_card_bijection__final_cardinality[where f="?f"])
    show "Finite ?P (finite_Z_range' 0 (Zlength s-1) (\<lambda>i. i=0 \<or> Znth (i-1) s 0 \<noteq> Znth (i+1) s 0))"
      by (rule finite_Z_range'_valid)
    show "Finite ?Q (Finite_Operations.Finite_subset (finite_result_string (Zlength s-2))
        (\<lambda>result. Zlength result = Zlength s-2 \<and> list_all (\<lambda>c. 97 \<le> c \<and> c < 123) result)
        (ObtainedByRemovingTwo s))" by (rule result_instance_valid)
    fix i assume P: "?P i"
    show "?Q (?f i)" using removal_at_preserves_lowercase__final_cardinality[OF _ LOWER, where i=i]
      P by (auto simp: ObtainedByRemovingTwo_def)
  next
    fix result assume Q: "?Q result"
    obtain i where I: "0 \<le> i \<and> i < Zlength s-1" and E: "result=?f i"
      using Q by (auto simp: ObtainedByRemovingTwo_def)
    obtain r where R: "?P r" and E': "?f r=?f i"
      using removal_representative_exists__final_cardinality[OF I] by blast
    show "\<exists>x. ?P x \<and> ?f x=result" using R E E' by auto
  next
    fix i j assume "?P i" "?P j" "?f i=?f j"
    then show "i=j" by (rule removal_representative_injective__final_cardinality)
  qed
  show ?thesis unfolding Spec_def
    using B removal_representative_count__final_cardinality[OF L] by simp
qed

end
