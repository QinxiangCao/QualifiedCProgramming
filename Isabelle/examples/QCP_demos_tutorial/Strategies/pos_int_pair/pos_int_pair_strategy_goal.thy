theory pos_int_pair_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "pos_int_pair_lib"
begin

named_theorems pos_int_pair_strategy_goal_vc_proofs "Primary VC proofs"

locale pos_int_pair_strategy_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation pos_int_pair_strategy0 :: "bool" where
  "pos_int_pair_strategy0 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair_y_only (sp) (sx) (sy))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = sx)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sv))))))))))"

abbreviation pos_int_pair_strategy1 :: "bool" where
  "pos_int_pair_strategy1 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair_x_only (sp) (sx) (sy))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = sy)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sv))))))))))"

abbreviation pos_int_pair_strategy2 :: "bool" where
  "pos_int_pair_strategy2 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair_y_only (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int (&(sp # ''int_pair'' ->ₛ ''a''))))))))))"

abbreviation pos_int_pair_strategy3 :: "bool" where
  "pos_int_pair_strategy3 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair_x_only (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int (&(sp # ''int_pair'' ->ₛ ''b''))))))))))"

abbreviation pos_int_pair_strategy4 :: "bool" where
  "pos_int_pair_strategy4 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((store_pos_int_pair_y_only (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy6 :: "bool" where
  "pos_int_pair_strategy6 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))) **
        ((store_pos_int_pair_x_only (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy8 :: "bool" where
  "pos_int_pair_strategy8 \<equiv>
    (\<forall> sy sx sp::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT &&
        (\<lceil>(sx >= 0)\<rceil>\<^sub>p) &&
        (\<lceil>(sy >= 0)\<rceil>\<^sub>p) && (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy9 :: "bool" where
  "pos_int_pair_strategy9 \<equiv>
    (\<forall> sy sx sp::int.
      ((TT &&
        (\<lceil>(sx >= 0)\<rceil>\<^sub>p) &&
        (\<lceil>(sy >= 0)\<rceil>\<^sub>p) &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy10 :: "bool" where
  "pos_int_pair_strategy10 \<equiv>
    (\<forall> sx sp sy::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT &&
        (\<lceil>(sx >= 0)\<rceil>\<^sub>p) && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy11 :: "bool" where
  "pos_int_pair_strategy11 \<equiv>
    (\<forall> sy sp sx::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT &&
        (\<lceil>(sy >= 0)\<rceil>\<^sub>p) && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy12 :: "bool" where
  "pos_int_pair_strategy12 \<equiv>
    (\<forall> sx sp sy::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT &&
        (\<lceil>(sx <= (INT_MAX :: int))\<rceil>\<^sub>p) && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy13 :: "bool" where
  "pos_int_pair_strategy13 \<equiv>
    (\<forall> sy sp sx::int.
      ((TT &&
       (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) |--
      ((TT &&
        (\<lceil>(sy <= (INT_MAX :: int))\<rceil>\<^sub>p) && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy5 :: "bool" where
  "pos_int_pair_strategy5 \<equiv>
    (\<forall> sx sp sy sx0::int.
      ((TT &&
        (\<lceil>(sx >= 0)\<rceil>\<^sub>p) &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''a'')) (sx))) **
        ((store_pos_int_pair_y_only (sp) (sx0) (sy))))) |--
      ((TT && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation pos_int_pair_strategy7 :: "bool" where
  "pos_int_pair_strategy7 \<equiv>
    (\<forall> sy sp sy0 sx::int.
      ((TT &&
        (\<lceil>(sy >= 0)\<rceil>\<^sub>p) &&
       (emp **
        ((poly_store FET_int (&(sp # ''int_pair'' ->ₛ ''b'')) (sy))) **
        ((store_pos_int_pair_x_only (sp) (sx) (sy0))))) |--
      ((TT && (emp **
        ((store_pos_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MAX", "store_pos_int_pair_x_only", "store_pos_int_pair_y_only", "store_pos_int_pair"]\<close>

end

locale pos_int_pair_Strategy_Correct = QCP32BE_Rules  + pos_int_pair_strategy_goal_Operations 
+
  assumes proof_of_pos_int_pair_strategy0: "pos_int_pair_strategy0"
  and proof_of_pos_int_pair_strategy1: "pos_int_pair_strategy1"
  and proof_of_pos_int_pair_strategy2: "pos_int_pair_strategy2"
  and proof_of_pos_int_pair_strategy3: "pos_int_pair_strategy3"
  and proof_of_pos_int_pair_strategy4: "pos_int_pair_strategy4"
  and proof_of_pos_int_pair_strategy6: "pos_int_pair_strategy6"
  and proof_of_pos_int_pair_strategy8: "pos_int_pair_strategy8"
  and proof_of_pos_int_pair_strategy9: "pos_int_pair_strategy9"
  and proof_of_pos_int_pair_strategy10: "pos_int_pair_strategy10"
  and proof_of_pos_int_pair_strategy11: "pos_int_pair_strategy11"
  and proof_of_pos_int_pair_strategy12: "pos_int_pair_strategy12"
  and proof_of_pos_int_pair_strategy13: "pos_int_pair_strategy13"
  and proof_of_pos_int_pair_strategy5: "pos_int_pair_strategy5"
  and proof_of_pos_int_pair_strategy7: "pos_int_pair_strategy7"

end
