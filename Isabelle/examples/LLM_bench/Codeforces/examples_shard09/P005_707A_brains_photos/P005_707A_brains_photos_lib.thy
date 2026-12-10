theory P005_707A_brains_photos_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "ListLib.Positional"
begin

definition Pixel :: "int \<Rightarrow> bool" where
  "Pixel c \<longleftrightarrow> c = 67 \<or> c = 77 \<or> c = 89 \<or> c = 87 \<or> c = 71 \<or> c = 66"

definition Pre :: "int list list \<Rightarrow> bool" where
  "Pre photo \<longleftrightarrow> True"

definition HasColor :: "int list list \<Rightarrow> bool" where
  "HasColor photo \<longleftrightarrow> (\<exists>row c. row \<in> set photo \<and> c \<in> set row \<and>
    (c = 67 \<or> c = 77 \<or> c = 89))"

definition Spec :: "int list list \<Rightarrow> bool \<Rightarrow> bool" where
  "Spec photo out \<longleftrightarrow> (out = True \<and> HasColor photo) \<or>
    (out = False \<and> \<not> HasColor photo)"

definition SolverReturnBridge :: "bool \<Rightarrow> int \<Rightarrow> bool" where
  "SolverReturnBridge out ret \<longleftrightarrow> (out = True \<and> ret = 1) \<or>
    (out = False \<and> ret = 0)" for out ret

lemma Zlength_concat_uniform__initialization:
  fixes rows :: "int list list" and width :: int
  assumes "list_all (\<lambda>row. Zlength row = width) rows"
  shows "Zlength (concat rows) = Zlength rows * width"
  using assms by (induction rows) (auto simp: algebra_simps)

lemma pre_rectangular_facts__initialization:
  fixes photo :: "int list list" and n m :: int and d :: "int list"
  assumes "n = Zlength photo"
    "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> Zlength (Znth i photo d) = m"
  shows "Zlength (concat photo) = n * m"
proof -
  have "list_all (\<lambda>row. Zlength row = m) photo"
  proof (unfold list_all_iff, intro ballI)
    fix row assume "row \<in> set photo"
    then obtain k where k: "k < length photo" "photo ! k = row"
      by (meson in_set_conv_nth)
    have "Zlength (Znth (int k) photo d) = m"
      using assms k by simp
    then show "Zlength row = m" using k by (simp add: Znth_def)
  qed
  then show ?thesis using assms(1) Zlength_concat_uniform__initialization by metis
qed

lemma has_color_concat_characterization__results:
  "HasColor photo \<longleftrightarrow>
    (\<exists>c. c \<in> set (concat photo) \<and> (c = 67 \<or> c = 77 \<or> c = 89))"
  by (auto simp: HasColor_def)

lemma Znth_In_range__results:
  fixes l :: "'a list" and i :: int and d :: 'a
  assumes "0 \<le> i \<and> i < Zlength l"
  shows "Znth i l d \<in> set l"
  using assms by (auto simp: Znth_def)

lemma In_Znth_Zlength__results:
  fixes l :: "'a list" and x d :: 'a
  assumes "x \<in> set l"
  shows "\<exists>i. (0 \<le> i \<and> i < Zlength l) \<and> Znth i l d = x"
proof -
  obtain k where k: "k < length l" "l ! k = x"
    using assms by (meson in_set_conv_nth)
  show ?thesis by (rule exI[of _ "int k"]) (use k in \<open>simp add: Znth_def\<close>)
qed

end
