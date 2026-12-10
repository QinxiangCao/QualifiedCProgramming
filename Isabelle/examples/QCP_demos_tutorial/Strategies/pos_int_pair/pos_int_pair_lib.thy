theory pos_int_pair_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

context QCP32BE_Operations
begin

definition store_pos_int_pair ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_pos_int_pair p x y = andp
    (andp (coq_prop (0 \<le> x)) (coq_prop (0 \<le> y)))
    (sepcon
      (store_int (eval_addr_expr (RE_addr_of
        (LE_arrow_field (RE_const p (FET_alias ''int_pair'')) ''a''))) x)
      (store_int (eval_addr_expr (RE_addr_of
        (LE_arrow_field (RE_const p (FET_alias ''int_pair'')) ''b''))) y))"

definition store_pos_int_pair_x_only ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_pos_int_pair_x_only p x y = andp
    (andp (coq_prop (0 \<le> x)) (coq_prop (0 \<le> y)))
    (store_int (eval_addr_expr (RE_addr_of
      (LE_arrow_field (RE_const p (FET_alias ''int_pair'')) ''a''))) x)"

definition store_pos_int_pair_y_only ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "store_pos_int_pair_y_only p x y = andp
    (andp (coq_prop (0 \<le> x)) (coq_prop (0 \<le> y)))
    (store_int (eval_addr_expr (RE_addr_of
      (LE_arrow_field (RE_const p (FET_alias ''int_pair'')) ''b''))) y)"

end

end
