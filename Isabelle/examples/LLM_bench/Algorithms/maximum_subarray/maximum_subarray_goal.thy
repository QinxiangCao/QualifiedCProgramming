theory maximum_subarray_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "maximum_subarray_lib"
begin

named_theorems maximum_subarray_goal_vc_proofs "Primary VC proofs"

locale maximum_subarray_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation max_return_wit_1 :: "bool" where
  "max_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int).
      ((a > b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(a = (max_Z a b :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int).
      ((a > b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(a = (max_Z a b :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_return_wit_1_split_goal_1 :: "bool" where
  "max_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int).
      ((a > b) \<longrightarrow>
      (a = (max_Z a b :: int))))"

abbreviation max_return_wit_2 :: "bool" where
  "max_return_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(b = (max_Z a b :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(b = (max_Z a b :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_return_wit_2_split_goal_1 :: "bool" where
  "max_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (b = (max_Z a b :: int))))"

abbreviation max_sub_array_safety_wit_1 :: "bool" where
  "max_sub_array_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_2 :: "bool" where
  "max_sub_array_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int).
      ((n = 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full arr n l)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_3 :: "bool" where
  "max_sub_array_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cur'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_4 :: "bool" where
  "max_sub_array_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''res'') # INT |->_)
  ** (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> (Znth 0 l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_5 :: "bool" where
  "max_sub_array_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> (Znth 0 l 0))
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> (Znth 0 l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_6 :: "bool" where
  "max_sub_array_safety_wit_6 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> cur)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((cur + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (cur + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> cur)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((cur + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (cur + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation max_sub_array_safety_wit_6_split_goal_1 :: "bool" where
  "max_sub_array_safety_wit_6_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> cur)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((cur + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_6_split_goal_2 :: "bool" where
  "max_sub_array_safety_wit_6_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> cur)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((INT_MIN) <= (cur + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_7 :: "bool" where
  "max_sub_array_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> retval_2)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation max_sub_array_safety_wit_8 :: "bool" where
  "max_sub_array_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cur'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> retval_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation max_sub_array_entail_wit_1 :: "bool" where
  "max_sub_array_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 l 0) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 l 0) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l (1::int) (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>(MaxSubarraySumPrefix l (1::int) (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MaxSubarraySumPrefix l (1::int) (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l (1::int) (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 l 0) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 l 0) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= (Znth 0 l 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_sub_array_entail_wit_1_split_goal_1 :: "bool" where
  "max_sub_array_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MaxSubarraySumPrefix l (1::int) (Znth 0 l 0))))"

abbreviation max_sub_array_entail_wit_1_split_goal_2 :: "bool" where
  "max_sub_array_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MaxSuffixSumPrefix l (1::int) (Znth 0 l 0))))"

abbreviation max_sub_array_entail_wit_1_split_goal_3 :: "bool" where
  "max_sub_array_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth 0 l 0) <= 1000000000)))"

abbreviation max_sub_array_entail_wit_1_split_goal_4 :: "bool" where
  "max_sub_array_entail_wit_1_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((-10000) <= (Znth 0 l 0))))"

abbreviation max_sub_array_entail_wit_1_split_goal_5 :: "bool" where
  "max_sub_array_entail_wit_1_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth 0 l 0) <= 1000000000)))"

abbreviation max_sub_array_entail_wit_1_split_goal_6 :: "bool" where
  "max_sub_array_entail_wit_1_split_goal_6 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((-10000) <= (Znth 0 l 0))))"

abbreviation max_sub_array_entail_wit_2 :: "bool" where
  "max_sub_array_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= retval_2)\<rceil>\<^sub>p &&
  \<lceil>(retval_2 <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l (i + 1) retval)\<rceil>\<^sub>p &&
  \<lceil>(MaxSubarraySumPrefix l (i + 1) retval_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MaxSubarraySumPrefix l (i + 1) retval_2)\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l (i + 1) retval)\<rceil>\<^sub>p &&
  \<lceil>(retval_2 <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= retval_2)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= retval)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_sub_array_entail_wit_2_split_goal_1 :: "bool" where
  "max_sub_array_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MaxSubarraySumPrefix l (i + 1) retval_2)))"

abbreviation max_sub_array_entail_wit_2_split_goal_2 :: "bool" where
  "max_sub_array_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MaxSuffixSumPrefix l (i + 1) retval)))"

abbreviation max_sub_array_entail_wit_2_split_goal_3 :: "bool" where
  "max_sub_array_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (retval_2 <= 1000000000)))"

abbreviation max_sub_array_entail_wit_2_split_goal_4 :: "bool" where
  "max_sub_array_entail_wit_2_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((-10000) <= retval_2)))"

abbreviation max_sub_array_entail_wit_2_split_goal_5 :: "bool" where
  "max_sub_array_entail_wit_2_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (retval <= 1000000000)))"

abbreviation max_sub_array_entail_wit_2_split_goal_6 :: "bool" where
  "max_sub_array_entail_wit_2_split_goal_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int) (retval::int) (retval_2::int).
      ((retval_2 = (max_Z res retval :: int)) \<longrightarrow>
      (retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((-10000) <= retval)))"

abbreviation max_sub_array_return_wit_1 :: "bool" where
  "max_sub_array_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(MaxSubarraySumPrefix l n res)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MaxSubarraySumPrefix l n res)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation max_sub_array_return_wit_1_split_goal_1 :: "bool" where
  "max_sub_array_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (cur::int) (res::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MaxSubarraySumPrefix l n res)))"

abbreviation max_sub_array_partial_solve_wit_1 :: "bool" where
  "max_sub_array_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(n ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((arr + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i arr (0::int) (0::int) n l)))))"

abbreviation max_sub_array_partial_solve_wit_2 :: "bool" where
  "max_sub_array_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int).
      ((n ~= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(n ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((arr + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i arr (0::int) (0::int) n l)))))"

abbreviation max_sub_array_partial_solve_wit_3 :: "bool" where
  "max_sub_array_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= cur)\<rceil>\<^sub>p &&
  \<lceil>(cur <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= res)\<rceil>\<^sub>p &&
  \<lceil>(res <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l i cur)\<rceil>\<^sub>p &&
  \<lceil>(MaxSubarraySumPrefix l i res)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((arr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i arr i (0::int) n l)))))"

abbreviation max_sub_array_partial_solve_wit_4 :: "bool" where
  "max_sub_array_partial_solve_wit_4 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= cur)\<rceil>\<^sub>p &&
  \<lceil>(cur <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= res)\<rceil>\<^sub>p &&
  \<lceil>(res <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l i cur)\<rceil>\<^sub>p &&
  \<lceil>(MaxSubarraySumPrefix l i res)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((arr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i arr i (0::int) n l)))))"

abbreviation max_sub_array_partial_solve_wit_5 :: "bool" where
  "max_sub_array_partial_solve_wit_5 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= cur)\<rceil>\<^sub>p &&
  \<lceil>(cur <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= res)\<rceil>\<^sub>p &&
  \<lceil>(res <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l i cur)\<rceil>\<^sub>p &&
  \<lceil>(MaxSubarraySumPrefix l i res)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)))))"

abbreviation max_sub_array_partial_solve_wit_6 :: "bool" where
  "max_sub_array_partial_solve_wit_6 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (i::int) (cur::int) (res::int) (retval::int).
      ((retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((-10000) <= cur) \<longrightarrow>
      (cur <= 1000000000) \<longrightarrow>
      ((-10000) <= res) \<longrightarrow>
      (res <= 1000000000) \<longrightarrow>
      (MaxSuffixSumPrefix l i cur) \<longrightarrow>
      (MaxSubarraySumPrefix l i res) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)) |-- (  \<lceil>(retval = (max_Z (Znth i l 0) (cur + (Znth i l 0)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= cur)\<rceil>\<^sub>p &&
  \<lceil>(cur <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= res)\<rceil>\<^sub>p &&
  \<lceil>(res <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(MaxSuffixSumPrefix l i cur)\<rceil>\<^sub>p &&
  \<lceil>(MaxSubarraySumPrefix l i res)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (-(10000::int)) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "MaxSubarraySumPrefix", "MaxSuffixSumPrefix", "IntArray.full", "(>=)", "(<=)", "List.list_all", "Zlength", "max_Z"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + maximum_subarray_goal_Operations 
+
  assumes proof_of_max_return_wit_1: "max_return_wit_1"
  and proof_of_max_return_wit_2: "max_return_wit_2"
  and proof_of_max_sub_array_safety_wit_1: "max_sub_array_safety_wit_1"
  and proof_of_max_sub_array_safety_wit_2: "max_sub_array_safety_wit_2"
  and proof_of_max_sub_array_safety_wit_3: "max_sub_array_safety_wit_3"
  and proof_of_max_sub_array_safety_wit_4: "max_sub_array_safety_wit_4"
  and proof_of_max_sub_array_safety_wit_5: "max_sub_array_safety_wit_5"
  and proof_of_max_sub_array_safety_wit_6: "max_sub_array_safety_wit_6"
  and proof_of_max_sub_array_safety_wit_7: "max_sub_array_safety_wit_7"
  and proof_of_max_sub_array_safety_wit_8: "max_sub_array_safety_wit_8"
  and proof_of_max_sub_array_entail_wit_1: "max_sub_array_entail_wit_1"
  and proof_of_max_sub_array_entail_wit_2: "max_sub_array_entail_wit_2"
  and proof_of_max_sub_array_return_wit_1: "max_sub_array_return_wit_1"
  and proof_of_max_sub_array_partial_solve_wit_1: "max_sub_array_partial_solve_wit_1"
  and proof_of_max_sub_array_partial_solve_wit_2: "max_sub_array_partial_solve_wit_2"
  and proof_of_max_sub_array_partial_solve_wit_3: "max_sub_array_partial_solve_wit_3"
  and proof_of_max_sub_array_partial_solve_wit_4: "max_sub_array_partial_solve_wit_4"
  and proof_of_max_sub_array_partial_solve_wit_5: "max_sub_array_partial_solve_wit_5"
  and proof_of_max_sub_array_partial_solve_wit_6: "max_sub_array_partial_solve_wit_6"

end
