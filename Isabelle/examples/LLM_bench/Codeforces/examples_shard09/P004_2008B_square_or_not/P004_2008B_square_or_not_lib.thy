theory P004_2008B_square_or_not_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "ListLib.Positional"
begin

definition OnBorder :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "OnBorder r c i j \<longleftrightarrow> i = 0 \<or> i = r - 1 \<or> j = 0 \<or> j = c - 1"

definition BeautifulFlat :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "BeautifulFlat r c s \<longleftrightarrow>
    1 \<le> r \<and> 1 \<le> c \<and> Zlength s = r * c \<and>
    (\<forall>i j. 0 \<le> i \<and> i < r \<longrightarrow> 0 \<le> j \<and> j < c \<longrightarrow>
      (OnBorder r c i j \<and> Znth (i * c + j) s 0 = 49) \<or>
      (\<not> OnBorder r c i j \<and> Znth (i * c + j) s 0 = 48))"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre s \<longleftrightarrow> (\<exists>r c. BeautifulFlat r c s)"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec s out \<longleftrightarrow>
    (out = 1 \<and> (\<exists>q. BeautifulFlat q q s)) \<or>
    (out = 0 \<and> \<not> (\<exists>q. BeautifulFlat q q s))"

end
