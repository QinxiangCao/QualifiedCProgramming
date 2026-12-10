theory functional_queue_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
    "Strategy_sll.sll_lib"
begin

context QCP32BE_Operations
begin

definition store_queue :: "addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_queue x l = exp (\<lambda>p1. exp (\<lambda>p2. exp (\<lambda>l1. exp (\<lambda>l2.
    \<lceil>l = l1 @ rev l2\<rceil>\<^sub>p &&
      (((store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''queue'')) ''l1''))) p1
        \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''queue'')) ''l2''))) p2)
        \<star>\<^sub>p sll_lib.QCP32BE_Operations.sll p1 l1)
        \<star>\<^sub>p sll_lib.QCP32BE_Operations.sll p2 l2)))))"

end

end
