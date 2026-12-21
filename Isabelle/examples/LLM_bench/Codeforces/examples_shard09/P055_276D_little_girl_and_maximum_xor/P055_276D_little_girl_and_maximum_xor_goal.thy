theory P055_276D_little_girl_and_maximum_xor_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P055_276D_little_girl_and_maximum_xor_lib"
begin

named_theorems P055_276D_little_girl_and_maximum_xor_goal_vc_proofs "Primary VC proofs"

locale P055_276D_little_girl_and_maximum_xor_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (l::int) (r::int).
      ((1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''x'') (l XOR r))
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (l::int) (r::int).
      (((l XOR r) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''x'') (l XOR r))
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (l::int) (r::int).
      (((l XOR r) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') (l XOR r))
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)) |-- (  \<lceil>(63 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 63)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>(b <= 63)\<rceil>\<^sub>p &&
  \<lceil>(0 <= b)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((((qcp_shiftr x b) AND 1) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>((b - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (b - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((((qcp_shiftr x b) AND 1) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>(63 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 63)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b ~= 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>((b + 1) <= 63)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b ~= 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>((b + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (b + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b ~= 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b ~= 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  (store_uint64 (cenv_variable_address qcp_selected_env ''l'') l)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''r'') r)
  ** (store_uint64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (l::int) (r::int).
      (((l XOR r) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= l)\<rceil>\<^sub>p &&
  \<lceil>(l <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 1000000000000000000)\<rceil>\<^sub>p &&
  \<lceil>(0 < (l XOR r))\<rceil>\<^sub>p &&
  \<lceil>((l XOR r) <= 18446744073709551615)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 63)\<rceil>\<^sub>p &&
  \<lceil>((63::int) <= 63)\<rceil>\<^sub>p &&
  \<lceil>(HighestBitScan l r (l XOR r) (63::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (l::int) (r::int).
      (((l XOR r) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(HighestBitScan l r (l XOR r) (63::int))\<rceil>\<^sub>p &&
  \<lceil>((l XOR r) <= 18446744073709551615)\<rceil>\<^sub>p &&
  \<lceil>(0 < (l XOR r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::int) (r::int).
      (((l XOR r) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (HighestBitScan l r (l XOR r) (63::int))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::int) (r::int).
      (((l XOR r) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((l XOR r) <= 18446744073709551615)))"

abbreviation solver_entail_wit_1_split_goal_3 :: "bool" where
  "solver_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (l::int) (r::int).
      (((l XOR r) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < (l XOR r))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (l::int) (r::int) (x::int) (b::int).
      ((((qcp_shiftr x b) AND 1) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= l)\<rceil>\<^sub>p &&
  \<lceil>(l <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 1000000000000000000)\<rceil>\<^sub>p &&
  \<lceil>(0 < x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 18446744073709551615)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b - 1))\<rceil>\<^sub>p &&
  \<lceil>((b - 1) <= 63)\<rceil>\<^sub>p &&
  \<lceil>(HighestBitScan l r x (b - 1))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (l::int) (r::int) (x::int) (b::int).
      ((((qcp_shiftr x b) AND 1) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(HighestBitScan l r x (b - 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b - 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((((qcp_shiftr x b) AND 1) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      (HighestBitScan l r x (b - 1))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((((qcp_shiftr x b) AND 1) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      (0 <= (b - 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b = 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec l r (unsigned_last_nbits (NOT 0) (64::int) :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b = 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec l r (unsigned_last_nbits (NOT 0) (64::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b = 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      (Spec l r (unsigned_last_nbits (NOT 0) (64::int) :: int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b ~= 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec l r (unsigned_last_nbits ((unsigned_last_nbits (qcp_shiftl 1 (b + 1)) (64::int) :: int) - 1) (64::int) :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b ~= 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec l r (unsigned_last_nbits ((unsigned_last_nbits (qcp_shiftl 1 (b + 1)) (64::int) :: int) - 1) (64::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::int) (r::int) (x::int) (b::int).
      ((b ~= 63) \<longrightarrow>
      (((qcp_shiftr x b) AND 1) ~= 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (0 < x) \<longrightarrow>
      (x <= 18446744073709551615) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (b <= 63) \<longrightarrow>
      (HighestBitScan l r x b) \<longrightarrow>
      (Spec l r (unsigned_last_nbits ((unsigned_last_nbits (qcp_shiftl 1 (b + 1)) (64::int) :: int) - 1) (64::int) :: int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (l::int) (r::int).
      (((l XOR r) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec l r (0::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (l::int) (r::int).
      (((l XOR r) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec l r (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::int) (r::int).
      (((l XOR r) = 0) \<longrightarrow>
      (1 <= l) \<longrightarrow>
      (l <= r) \<longrightarrow>
      (r <= 1000000000000000000) \<longrightarrow>
      (Spec l r (0::int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["unsigned_last_nbits", "Spec", "HighestBitScan"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P055_276D_little_girl_and_maximum_xor_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_safety_wit_6: "solver_safety_wit_6"
  and proof_of_solver_safety_wit_7: "solver_safety_wit_7"
  and proof_of_solver_safety_wit_8: "solver_safety_wit_8"
  and proof_of_solver_safety_wit_9: "solver_safety_wit_9"
  and proof_of_solver_safety_wit_10: "solver_safety_wit_10"
  and proof_of_solver_safety_wit_11: "solver_safety_wit_11"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"

end
