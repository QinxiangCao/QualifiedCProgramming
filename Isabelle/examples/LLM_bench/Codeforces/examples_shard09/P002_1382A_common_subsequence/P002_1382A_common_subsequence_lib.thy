theory P002_1382A_common_subsequence_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
    "ListLib.IndexedElements" "MaxMinLib.MaxMin"
begin

definition Pre :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "Pre a b = True"

definition CommonNonempty :: "int list \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "CommonNonempty a b c \<longleftrightarrow>
    c \<noteq> [] \<and> IndexedElements.is_subsequence c a \<and>
    IndexedElements.is_subsequence c b"

definition Spec :: "int list \<Rightarrow> int list \<Rightarrow> int list option \<Rightarrow> bool" where
  "Spec a b out \<longleftrightarrow>
    (out = None \<and> \<not> (\<exists>c. CommonNonempty a b c)) \<or>
    (\<exists>c. out = Some c \<and>
      MaxMin.min_object_of_subset ((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool)
        (CommonNonempty a b) Positional.Zlength c)"

end
