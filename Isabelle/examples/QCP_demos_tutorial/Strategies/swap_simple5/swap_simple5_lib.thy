theory swap_simple5_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "swap_simple5_c_program"
begin

context QCP32BE_Operations
begin

abbreviation int_pair_cell where
  "int_pair_cell p f v \<equiv> store_int
    (field_address_for_arch CArch.Arch32.ptr_size swap_simple5_c_program.ProgramCEnv p (COT_base (FET_struct ''int_pair'')) f) v"

definition store_int_pair ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_int_pair p x y = sepcon
    (int_pair_cell p ''a'' x)
    (int_pair_cell p ''b'' y)"

definition store_int_pair_x_only ::
  "addr \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_int_pair_x_only p x =
    int_pair_cell p ''a'' x"

definition store_int_pair_y_only ::
  "addr \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_int_pair_y_only p y =
    int_pair_cell p ''b'' y"

end

end
