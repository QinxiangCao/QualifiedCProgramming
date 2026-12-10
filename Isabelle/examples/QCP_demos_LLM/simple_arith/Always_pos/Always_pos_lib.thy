theory Always_pos_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition Always_pos :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "Always_pos a b c = (if a = 0 then 0 else
    if 0 \<le> b * b - 4 * a * c then 0 else if 0 < a then 1 else 0)"

end
