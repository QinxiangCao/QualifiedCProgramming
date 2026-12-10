theory P011_460A_vasya_and_socks_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition Pre :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "Pre n m \<longleftrightarrow> True"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec n m out \<longleftrightarrow>
    0 < out \<and>
    (\<forall>d. 1 \<le> d \<and> d \<le> out \<longrightarrow> 0 < n + (d - 1) div m - (d - 1)) \<and>
    n + out div m - out = 0"

end
