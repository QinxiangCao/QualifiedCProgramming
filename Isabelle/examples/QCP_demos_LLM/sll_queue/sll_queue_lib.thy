theory sll_queue_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
    "Strategy_sll.sll_lib"
begin

context QCP32BE_Operations
begin

definition store_queue :: "addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_queue x l = exp (\<lambda>h. exp (\<lambda>t. exp (\<lambda>u. exp (\<lambda>v.
    \<lceil>t \<noteq> 0\<rceil>\<^sub>p &&
      ((((store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''queue'')) ''head''))) h
        \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_alias ''queue'')) ''tail''))) t)
        \<star>\<^sub>p sllseg h t l)
        \<star>\<^sub>p store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const t (FET_alias ''list'')) ''data''))) u)
        \<star>\<^sub>p store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const t (FET_alias ''list'')) ''next''))) v)))))"

end

end
