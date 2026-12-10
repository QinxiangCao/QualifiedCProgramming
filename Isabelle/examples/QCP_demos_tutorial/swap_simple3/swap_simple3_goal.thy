theory swap_simple3_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_swap_simple3.swap_simple3_lib" "Strategy_swap_simple3.swap_simple3_strategy_goal"
begin

named_theorems swap_simple3_goal_vc_proofs "Primary VC proofs"

locale swap_simple3_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation swap_int_pair_return_wit_1 :: "bool" where
  "swap_int_pair_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p y x)) |-- (  (store_int_pair p y x))))"

abbreviation swap_int_pair_partial_solve_wit_1 :: "bool" where
  "swap_int_pair_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> x)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> y))))"

abbreviation swap_int_pair_partial_solve_wit_2 :: "bool" where
  "swap_int_pair_partial_solve_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> y)
  ** (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> x))))"

abbreviation swap_int_pair_partial_solve_wit_3 :: "bool" where
  "swap_int_pair_partial_solve_wit_3 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  (&(p # ''int_pair'' ->ₛ ''a'') # INT |->_)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> y))))"

abbreviation swap_int_pair_partial_solve_wit_4 :: "bool" where
  "swap_int_pair_partial_solve_wit_4 \<equiv>
    (\<forall> (y::int) (p::int).
      ((  (store_int_pair p y y)) |-- (  (&(p # ''int_pair'' ->ₛ ''b'') # INT |->_)
  ** (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> y))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["store_int_pair"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + swap_simple3_goal_Operations  + swap_simple3_strategy_goal.swap_simple3_Strategy_Correct 
+
  assumes proof_of_swap_int_pair_return_wit_1: "swap_int_pair_return_wit_1"
  and proof_of_swap_int_pair_partial_solve_wit_1: "swap_int_pair_partial_solve_wit_1"
  and proof_of_swap_int_pair_partial_solve_wit_2: "swap_int_pair_partial_solve_wit_2"
  and proof_of_swap_int_pair_partial_solve_wit_3: "swap_int_pair_partial_solve_wit_3"
  and proof_of_swap_int_pair_partial_solve_wit_4: "swap_int_pair_partial_solve_wit_4"

end
