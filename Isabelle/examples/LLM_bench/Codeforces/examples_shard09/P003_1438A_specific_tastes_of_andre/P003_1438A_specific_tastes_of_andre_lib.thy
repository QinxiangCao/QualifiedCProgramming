theory P003_1438A_specific_tastes_of_andre_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition Pre :: "int \<Rightarrow> bool" where
  "Pre n \<longleftrightarrow> True"

definition Perfect :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "Perfect n a \<longleftrightarrow>
    Zlength a = n \<and> list_all (\<lambda>x. 1 \<le> x \<and> x \<le> 100) a \<and>
    (\<forall>l r. (0 \<le> l \<and> l < r) \<and> r \<le> n \<longrightarrow>
      (r - l) dvd foldr (+) (sublist l r a) 0)"

definition Spec :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "Spec n out \<longleftrightarrow> Perfect n out"

definition VerdictCode :: "bool \<Rightarrow> int \<Rightarrow> bool" where
  "VerdictCode answer code \<longleftrightarrow>
    (answer = True \<and> code = 1) \<or>
    (answer = False \<and> code = 0)"

end
