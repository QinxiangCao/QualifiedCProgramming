theory swap_simple5_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "swap_simple5_lib"
begin

named_theorems swap_simple5_strategy_goal_vc_proofs "Primary VC proofs"

locale swap_simple5_strategy_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation swap_simple5_strategy0 :: "bool" where
  "swap_simple5_strategy0 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair_y_only (sp) (sy))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = sx)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sv))))))))))"

abbreviation swap_simple5_strategy1 :: "bool" where
  "swap_simple5_strategy1 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair_x_only (sp) (sx))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = sy)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sv))))))))))"

abbreviation swap_simple5_strategy2 :: "bool" where
  "swap_simple5_strategy2 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair_y_only (sp) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int (&(sp # ''int_pair'' ->ₛ ''a''))))))))))"

abbreviation swap_simple5_strategy3 :: "bool" where
  "swap_simple5_strategy3 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair_x_only (sp) (sx))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int (&(sp # ''int_pair'' ->ₛ ''b''))))))))))"

abbreviation swap_simple5_strategy4 :: "bool" where
  "swap_simple5_strategy4 \<equiv>
    (\<forall> sx sp sy::int.
      ((TT &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((store_int_pair_y_only (sp) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation swap_simple5_strategy5 :: "bool" where
  "swap_simple5_strategy5 \<equiv>
    (\<forall> sy sp sx::int.
      ((TT &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))) **
        ((store_int_pair_x_only (sp) (sx))))) |--
      ((TT && (emp **
        ((store_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation swap_simple5_strategy6 :: "bool" where
  "swap_simple5_strategy6 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation swap_simple5_strategy7 :: "bool" where
  "swap_simple5_strategy7 \<equiv>
    (\<forall> sx sy sp::int.
      ((TT &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["store_int_pair_x_only", "store_int_pair_y_only", "store_int_pair"]\<close>

end

locale swap_simple5_Strategy_Correct = QCP32BE_Rules  + swap_simple5_strategy_goal_Operations 
+
  assumes proof_of_swap_simple5_strategy0: "swap_simple5_strategy0"
  and proof_of_swap_simple5_strategy1: "swap_simple5_strategy1"
  and proof_of_swap_simple5_strategy2: "swap_simple5_strategy2"
  and proof_of_swap_simple5_strategy3: "swap_simple5_strategy3"
  and proof_of_swap_simple5_strategy4: "swap_simple5_strategy4"
  and proof_of_swap_simple5_strategy5: "swap_simple5_strategy5"
  and proof_of_swap_simple5_strategy6: "swap_simple5_strategy6"
  and proof_of_swap_simple5_strategy7: "swap_simple5_strategy7"

end
