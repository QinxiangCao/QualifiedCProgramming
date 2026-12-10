theory swap_simple3_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

context QCP32BE_Operations
begin

definition store_int_pair ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_int_pair p x y = sepcon
    (store_int (eval_addr_expr (RE_addr_of
      (LE_arrow_field (RE_const p (FET_alias ''int_pair'')) ''a''))) x)
    (store_int (eval_addr_expr (RE_addr_of
      (LE_arrow_field (RE_const p (FET_alias ''int_pair'')) ''b''))) y)"

end

end
