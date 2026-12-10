theory swap_simple4_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "swap_simple4_lib"
begin

named_theorems swap_simple4_strategy_goal_vc_proofs "Primary VC proofs"

locale swap_simple4_strategy_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation swap_simple4_strategy0 :: "bool" where
  "swap_simple4_strategy0 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation swap_simple4_strategy1 :: "bool" where
  "swap_simple4_strategy1 \<equiv>
    (\<forall> sx sy sp::int.
      ((TT &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["store_int_pair"]\<close>

end

locale swap_simple4_Strategy_Correct = QCP32BE_Rules  + swap_simple4_strategy_goal_Operations 
+
  assumes proof_of_swap_simple4_strategy0: "swap_simple4_strategy0"
  and proof_of_swap_simple4_strategy1: "swap_simple4_strategy1"

end
