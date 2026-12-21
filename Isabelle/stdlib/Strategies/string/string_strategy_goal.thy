theory string_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Stdlib_StringLib" "string_c_program"
begin

named_theorems string_strategy_goal_vc_proofs "Primary VC proofs"

locale string_strategy_goal_Operations = QCP32BE_Operations  + CEnv string_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> string_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation string_strategy1 :: "bool" where
  "string_strategy1 \<equiv>
    (\<forall> sp::int. \<forall> sl::(int list).
      ((TT &&
       (emp **
        ((store_string (sp) (sl))))) |--
      ((TT && (emp **
        ((CharArray.full (sp) (((string_length (sl) :: int) + 1)) ((c_string (sl) :: (int list))))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

abbreviation string_strategy2 :: "bool" where
  "string_strategy2 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sp::int.
      (ALL sl::(int list).
      (TT && (emp **
        ((CharArray.full (sp) (((string_length (sl) :: int) + 1)) ((c_string (sl) :: (int list))))))) -*
      (TT && (emp **
        ((store_string (sp) (sl))))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale string_Strategy_Correct = QCP32BE_Rules  + string_strategy_goal_Operations 
+
  assumes proof_of_string_strategy1: "string_strategy1"
  and proof_of_string_strategy2: "string_strategy2"

end
