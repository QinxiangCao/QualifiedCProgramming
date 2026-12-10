theory functional_queue_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_sll.sll_lib" "functional_queue_lib"
begin

named_theorems functional_queue_strategy_goal_vc_proofs "Primary VC proofs"

locale functional_queue_strategy_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation functional_queue_strategy0 :: "bool" where
  "functional_queue_strategy0 \<equiv>
    (\<forall> sp::int. \<forall> sl0::(int list).
      ((TT &&
       (emp **
        ((store_queue (sp) (sl0))))) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (TT &&
        (\<lceil>(sl0 = sl1)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((store_queue (sp) (sl1))))))))))"

abbreviation functional_queue_strategy1 :: "bool" where
  "functional_queue_strategy1 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (ALL sl2::(int list).
      (ALL sx2::int.
      (ALL sx1::int.
      (TT &&
        (\<lceil>(sx1 = sx2)\<rceil>\<^sub>p) &&
        (\<lceil>(sl1 = sl2)\<rceil>\<^sub>p) && (emp)) -*
      (TT &&
        (\<lceil>(((#) (sx1) (sl1) :: (int list)) = ((#) (sx2) (sl2) :: (int list)))\<rceil>\<^sub>p) && (emp)))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["(#)", "store_queue"]\<close>

end

locale functional_queue_Strategy_Correct = QCP32BE_Rules  + functional_queue_strategy_goal_Operations 
+
  assumes proof_of_functional_queue_strategy0: "functional_queue_strategy0"
  and proof_of_functional_queue_strategy1: "functional_queue_strategy1"

end
