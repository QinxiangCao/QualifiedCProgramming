theory functional_queue_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "functional_queue_c_program"
    "Strategy_sll.sll_lib"
begin

abbreviation functional_queue_queue_l1 where
  "functional_queue_queue_l1 p \<equiv> field_address_for_arch CArch.Arch32.ptr_size functional_queue_c_program.ProgramCEnv p (COT_base (FET_struct ''queue'')) ''l1''"

abbreviation functional_queue_queue_l2 where
  "functional_queue_queue_l2 p \<equiv> field_address_for_arch CArch.Arch32.ptr_size functional_queue_c_program.ProgramCEnv p (COT_base (FET_struct ''queue'')) ''l2''"

context QCP32BE_Operations
begin

definition store_queue :: "addr \<Rightarrow> int list \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_queue x l = exp (\<lambda>p1. exp (\<lambda>p2. exp (\<lambda>l1. exp (\<lambda>l2.
    \<lceil>l = l1 @ rev l2\<rceil>\<^sub>p &&
      (((store_ptr (functional_queue_queue_l1 x) p1
        \<star>\<^sub>p store_ptr (functional_queue_queue_l2 x) p2)
        \<star>\<^sub>p sll_lib.QCP32BE_Operations.sll p1 l1)
        \<star>\<^sub>p sll_lib.QCP32BE_Operations.sll p2 l2)))))"

end

end
