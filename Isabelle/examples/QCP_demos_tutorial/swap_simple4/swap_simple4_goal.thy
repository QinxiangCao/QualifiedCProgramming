theory swap_simple4_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_swap_simple4.swap_simple4_lib" "Strategy_swap_simple4.swap_simple4_strategy_goal"
begin

named_theorems swap_simple4_goal_vc_proofs "Primary VC proofs"

locale swap_simple4_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation swap_int_pair_entail_wit_1 :: "bool" where
  "swap_int_pair_entail_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (&(''p'') # PTR |-> p)
  ** (store_int_pair p x y)) |-- (  (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> y)
  ** (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> x)
  ** (&(''p'') # PTR |-> p))))"

abbreviation swap_int_pair_entail_wit_2 :: "bool" where
  "swap_int_pair_entail_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (&(''temp'') # INT |-> x)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> x)
  ** (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> y)
  ** (&(''p'') # PTR |-> p)) |-- (  (store_int_pair p y x)
  ** (&(''temp'') # INT |-> x)
  ** (&(''p'') # PTR |-> p))))"

abbreviation swap_int_pair_return_wit_1 :: "bool" where
  "swap_int_pair_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p y x)) |-- (  (store_int_pair p y x))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["store_int_pair"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + swap_simple4_goal_Operations  + swap_simple4_strategy_goal.swap_simple4_Strategy_Correct 
+
  assumes proof_of_swap_int_pair_entail_wit_1: "swap_int_pair_entail_wit_1"
  and proof_of_swap_int_pair_entail_wit_2: "swap_int_pair_entail_wit_2"
  and proof_of_swap_int_pair_return_wit_1: "swap_int_pair_return_wit_1"

end
