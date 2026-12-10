theory div_test_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition Pos_Div :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "Pos_Div a b fallback =
    (if b = 0 then fallback
     else let c = zquot a b in if c < 0 then fallback else c)"

end
