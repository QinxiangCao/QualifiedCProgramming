theory swap_simple1_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "swap_simple1_lib"
begin

named_theorems swap_simple1_goal_vc_proofs "Primary VC proofs"

locale swap_simple1_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation swap_int_pair_entail_wit_1 :: "bool" where
  "swap_int_pair_entail_wit_1 \<equiv>
    (
(\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> x)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> y))))) \<or>
(
(\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> x)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> y)))))"

abbreviation swap_int_pair_entail_wit_1_split_goal_spatial :: "bool" where
  "swap_int_pair_entail_wit_1_split_goal_spatial \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> x)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> y))))"

abbreviation swap_int_pair_return_wit_1 :: "bool" where
  "swap_int_pair_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (y::int) (p::int).
      ((  (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> y)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> x)) |-- (  (store_int_pair p y x))))) \<or>
(
(\<forall> (x::int) (y::int) (p::int).
      ((x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      ((  (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> y)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> x)) |-- (  (store_int_pair p y x))))))"

abbreviation swap_int_pair_return_wit_1_split_goal_spatial :: "bool" where
  "swap_int_pair_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      ((  (&(p # ''int_pair'' ->ₛ ''a'') # INT |-> y)
  ** (&(p # ''int_pair'' ->ₛ ''b'') # INT |-> x)) |-- (  (store_int_pair p y x)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "store_int_pair"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + swap_simple1_goal_Operations 
+
  assumes proof_of_swap_int_pair_entail_wit_1: "swap_int_pair_entail_wit_1"
  and proof_of_swap_int_pair_return_wit_1: "swap_int_pair_return_wit_1"

end
