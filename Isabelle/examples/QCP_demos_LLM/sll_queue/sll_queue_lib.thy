theory sll_queue_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "sll_queue_c_program"
    "Strategy_sll.sll_lib"
begin

abbreviation sll_queue_queue_head where
  "sll_queue_queue_head p \<equiv> field_address_for_arch CArch.Arch32.ptr_size sll_queue_c_program.ProgramCEnv p (COT_base (FET_struct ''queue'')) ''head''"

abbreviation sll_queue_queue_tail where
  "sll_queue_queue_tail p \<equiv> field_address_for_arch CArch.Arch32.ptr_size sll_queue_c_program.ProgramCEnv p (COT_base (FET_struct ''queue'')) ''tail''"

abbreviation sll_queue_list_data where
  "sll_queue_list_data p \<equiv> field_address_for_arch CArch.Arch32.ptr_size sll_queue_c_program.ProgramCEnv p (COT_base (FET_struct ''list'')) ''data''"

abbreviation sll_queue_list_next where
  "sll_queue_list_next p \<equiv> field_address_for_arch CArch.Arch32.ptr_size sll_queue_c_program.ProgramCEnv p (COT_base (FET_struct ''list'')) ''next''"

context QCP32BE_Operations
begin

definition store_queue :: "addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_queue x l = exp (\<lambda>h. exp (\<lambda>t. exp (\<lambda>u. exp (\<lambda>v.
    \<lceil>t \<noteq> 0\<rceil>\<^sub>p &&
      ((((store_ptr (sll_queue_queue_head x) h
        \<star>\<^sub>p store_ptr (sll_queue_queue_tail x) t)
        \<star>\<^sub>p sllseg h t l)
        \<star>\<^sub>p store_int (sll_queue_list_data t) u)
        \<star>\<^sub>p store_ptr (sll_queue_list_next t) v)))))"

end

end
