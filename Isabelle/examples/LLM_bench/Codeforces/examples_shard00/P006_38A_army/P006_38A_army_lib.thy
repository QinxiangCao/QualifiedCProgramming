theory P006_38A_army_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "ListLib.Length"
begin

definition Pre :: "int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre n years a b \<longleftrightarrow>
    2 \<le> n \<and> n \<le> 100 \<and>
    Zlength years = n - 1 \<and>
    list_all (\<lambda>d. 1 \<le> d \<and> d \<le> 100) years \<and>
    1 \<le> a \<and> a < b \<and> b \<le> n"

definition Spec :: "int \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec n years a b out \<longleftrightarrow>
    out = foldr (+) (sublist (a - 1) (b - 1) years) 0"

lemma Spec_succ__loop_step:
  "\<forall>n years a i ans.
    1 \<le> a \<longrightarrow>
    a \<le> i \<longrightarrow>
    i \<le> Zlength years \<longrightarrow>
    Spec n years a i ans \<longrightarrow>
    Spec n years a (i + 1) (ans + Znth i (0 # years) 0)"
proof (intro allI impI)
  fix n years a i ans
  assume ha: "1 \<le> a" and hai: "a \<le> i"
    and hi: "i \<le> Zlength years" and hs: "Spec n years a i ans"
  have split: "sublist (a - 1) i years =
    sublist (a - 1) (i - 1) years @ sublist (i - 1) i years"
    using sublist_split[of "a - 1" "i - 1" i years] ha hai hi by linarith
  have single: "sublist (i - 1) i years = [Znth (i - 1) years 0]"
    using sublist_single[of "i - 1" years 0] ha hai hi by simp
  have nth: "Znth i (0 # years) 0 = Znth (i - 1) years 0"
    using ha hai by (intro Znth_cons; linarith)
  have fold: "\<And>(xs :: int list) z.
    foldr (+) xs z = sum_list xs + z"
  proof -
    fix xs :: "int list" and z :: int
    show "foldr (+) xs z = sum_list xs + z"
      by (induction xs) (simp_all add: add.assoc)
  qed
  show "Spec n years a (i + 1) (ans + Znth i (0 # years) 0)"
    using hs by (simp add: Spec_def split single nth fold)
qed

end
