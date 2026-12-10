theory dll_queue_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "dll_queue_lib"
begin

named_theorems dll_queue_strategy_goal_vc_proofs "Primary VC proofs"

locale dll_queue_strategy_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation dll_queue_strategy0 :: "bool" where
  "dll_queue_strategy0 \<equiv>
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

abbreviation dll_queue_strategy1 :: "bool" where
  "dll_queue_strategy1 \<equiv>
    (\<forall> sp sq::int. \<forall> sl0::(int list). \<forall> sr::int.
      ((TT &&
       (emp **
        ((dllseg (sp) ((0::int)) (sq) (sr) (sl0))))) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (TT &&
        (\<lceil>(sl0 = sl1)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((dllseg (sp) ((0::int)) (sq) (sr) (sl1))))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["dllseg", "store_queue"]\<close>

end

locale dll_queue_Strategy_Correct = QCP32BE_Rules  + dll_queue_strategy_goal_Operations 
+
  assumes proof_of_dll_queue_strategy0: "dll_queue_strategy0"
  and proof_of_dll_queue_strategy1: "dll_queue_strategy1"

end
