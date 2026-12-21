theory pos_int_pair_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "pos_int_pair_c_program"
begin

context QCP32BE_Operations
begin

abbreviation int_pair_cell where
  "int_pair_cell p f v \<equiv> store_int
    (field_address_for_arch CArch.Arch32.ptr_size pos_int_pair_c_program.ProgramCEnv p (COT_base (FET_struct ''int_pair'')) f) v"

definition store_pos_int_pair ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_pos_int_pair p x y = andp
    (andp (coq_prop (0 \<le> x)) (coq_prop (0 \<le> y)))
    (sepcon
      (int_pair_cell p ''a'' x)
      (int_pair_cell p ''b'' y))"

definition store_pos_int_pair_x_only ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_pos_int_pair_x_only p x y = andp
    (andp (coq_prop (0 \<le> x)) (coq_prop (0 \<le> y)))
    (int_pair_cell p ''a'' x)"

definition store_pos_int_pair_y_only ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_pos_int_pair_y_only p x y = andp
    (andp (coq_prop (0 \<le> x)) (coq_prop (0 \<le> y)))
    (int_pair_cell p ''b'' y)"

end

end
