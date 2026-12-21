theory P047_1582D_vupsen_pupsen_and_0_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P047_1582D_vupsen_pupsen_and_0_lib"
begin

named_theorems P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs "Primary VC proofs"

locale P047_1582D_vupsen_pupsen_and_0_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation llabs_safety_wit_1 :: "bool" where
  "llabs_safety_wit_1 \<equiv>
    (\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(x ~= (-9223372036854775808))\<rceil>\<^sub>p))))"

abbreviation llabs_safety_wit_2 :: "bool" where
  "llabs_safety_wit_2 \<equiv>
    (\<forall> (x::int).
      (((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation llabs_return_wit_1 :: "bool" where
  "llabs_return_wit_1 \<equiv>
    (
(\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((-x) = (Zabs x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((-x) = (Zabs x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation llabs_return_wit_1_split_goal_1 :: "bool" where
  "llabs_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      ((-x) = (Zabs x))))"

abbreviation llabs_return_wit_2 :: "bool" where
  "llabs_return_wit_2 \<equiv>
    (
(\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      ((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = (Zabs x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      ((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = (Zabs x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation llabs_return_wit_2_split_goal_1 :: "bool" where
  "llabs_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      ((-10000) <= x) \<longrightarrow>
      (x <= 10000) \<longrightarrow>
      (x = (Zabs x))))"

abbreviation gcdll_safety_wit_1 :: "bool" where
  "gcdll_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''r''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a_2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b_2)) |-- (  \<lceil>((a_2 ~= (-9223372036854775808)) | (b_2 ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(b_2 ~= 0)\<rceil>\<^sub>p))))"

abbreviation gcdll_safety_wit_2 :: "bool" where
  "gcdll_safety_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 = 0) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''a'') a_2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b_2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation gcdll_safety_wit_3 :: "bool" where
  "gcdll_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((a_2 < 0) \<longrightarrow>
      (1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 = 0) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''a'') a_2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b_2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation gcdll_entail_wit_1 :: "bool" where
  "gcdll_entail_wit_1 \<equiv>
    (\<forall> (a::int) (b::int).
      ((1 <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 10000)\<rceil>\<^sub>p &&
  \<lceil>((GcdValue a b :: int) = (GcdValue a b :: int))\<rceil>\<^sub>p
  &&  emp))))"

abbreviation gcdll_entail_wit_2 :: "bool" where
  "gcdll_entail_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= b_2)\<rceil>\<^sub>p &&
  \<lceil>(b_2 <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (a_2 % b_2))\<rceil>\<^sub>p &&
  \<lceil>((a_2 % b_2) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>((GcdValue b_2 (a_2 % b_2) :: int) = (GcdValue a b :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((GcdValue b_2 (a_2 % b_2) :: int) = (GcdValue a b :: int))\<rceil>\<^sub>p &&
  \<lceil>((a_2 % b_2) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (a_2 % b_2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation gcdll_entail_wit_2_split_goal_1 :: "bool" where
  "gcdll_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 ~= 0) \<longrightarrow>
      ((GcdValue b_2 (a_2 % b_2) :: int) = (GcdValue a b :: int))))"

abbreviation gcdll_entail_wit_2_split_goal_2 :: "bool" where
  "gcdll_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 ~= 0) \<longrightarrow>
      ((a_2 % b_2) <= 10000)))"

abbreviation gcdll_entail_wit_2_split_goal_3 :: "bool" where
  "gcdll_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 ~= 0) \<longrightarrow>
      (0 <= (a_2 % b_2))))"

abbreviation gcdll_return_wit_1 :: "bool" where
  "gcdll_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((a_2 >= 0) \<longrightarrow>
      (1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(a_2 = (GcdValue a b :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((a_2 >= 0) \<longrightarrow>
      (1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(a_2 = (GcdValue a b :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation gcdll_return_wit_1_split_goal_1 :: "bool" where
  "gcdll_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (a_2::int) (b_2::int).
      ((a_2 >= 0) \<longrightarrow>
      (1 <= a_2) \<longrightarrow>
      (a_2 <= 10000) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= 10000) \<longrightarrow>
      ((GcdValue a_2 b_2 :: int) = (GcdValue a b :: int)) \<longrightarrow>
      (b_2 = 0) \<longrightarrow>
      (a_2 = (GcdValue a b :: int))))"

abbreviation pair_fill_safety_wit_1 :: "bool" where
  "pair_fill_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation pair_fill_safety_wit_2 :: "bool" where
  "pair_fill_safety_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>((b ~= (-9223372036854775808)) | (retval_3 ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(retval_3 ~= 0)\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>((b ~= (-9223372036854775808)) | (retval_3 ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(retval_3 ~= 0)\<rceil>\<^sub>p)))))"

abbreviation pair_fill_safety_wit_2_split_goal_1 :: "bool" where
  "pair_fill_safety_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>((b ~= (-9223372036854775808)) | (retval_3 ~= (-1)))\<rceil>\<^sub>p))))"

abbreviation pair_fill_safety_wit_2_split_goal_2 :: "bool" where
  "pair_fill_safety_wit_2_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(retval_3 ~= 0)\<rceil>\<^sub>p))))"

abbreviation pair_fill_safety_wit_3 :: "bool" where
  "pair_fill_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))
  ** (Int64Array.undef_seg out (1::int) (2::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation pair_fill_safety_wit_4 :: "bool" where
  "pair_fill_safety_wit_4 \<equiv>
    (
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))
  ** (Int64Array.undef_seg out (1::int) (2::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(((-a) ~= (-9223372036854775808)) | (retval_3 ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(retval_3 ~= 0)\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))
  ** (Int64Array.undef_seg out (1::int) (2::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(((-a) ~= (-9223372036854775808)) | (retval_3 ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(retval_3 ~= 0)\<rceil>\<^sub>p)))))"

abbreviation pair_fill_safety_wit_4_split_goal_1 :: "bool" where
  "pair_fill_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))
  ** (Int64Array.undef_seg out (1::int) (2::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(((-a) ~= (-9223372036854775808)) | (retval_3 ~= (-1)))\<rceil>\<^sub>p))))"

abbreviation pair_fill_safety_wit_4_split_goal_2 :: "bool" where
  "pair_fill_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))
  ** (Int64Array.undef_seg out (1::int) (2::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(retval_3 ~= 0)\<rceil>\<^sub>p))))"

abbreviation pair_fill_safety_wit_5 :: "bool" where
  "pair_fill_safety_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))
  ** (Int64Array.undef_seg out (1::int) (2::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''g'') retval_3)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(a ~= (-9223372036854775808))\<rceil>\<^sub>p))))"

abbreviation pair_fill_return_wit_1 :: "bool" where
  "pair_fill_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) ((-a) \<div> retval_3))
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))) |-- (  EX pair_out::(int list).
  \<lceil>(OutputPrefix (a # (b # ([] :: int list))) pair_out (0::int))\<rceil>\<^sub>p
  &&  (Int64Array.full out (2::int) pair_out)))))) \<or>
(
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      (((b \<div> retval_3) <= INT64_MAX) \<longrightarrow>
      (((-a) \<div> retval_3) <= INT64_MAX) \<longrightarrow>
      ((b \<div> retval_3) >= INT64_MIN) \<longrightarrow>
      (((-a) \<div> retval_3) >= INT64_MIN) \<longrightarrow>
      (retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) ((-a) \<div> retval_3))
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))) |-- (  EX pair_out::(int list).
  \<lceil>(OutputPrefix (a # (b # ([] :: int list))) pair_out (0::int))\<rceil>\<^sub>p
  &&  (Int64Array.full out (2::int) pair_out))))))"

abbreviation pair_fill_partial_solve_wit_1 :: "bool" where
  "pair_fill_partial_solve_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (out::int).
      (((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (Int64Array.undef_full out (2::int))) |-- (  \<lceil>((-10000) <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= 10000)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p
  &&  (Int64Array.undef_full out (2::int))))))"

abbreviation pair_fill_partial_solve_wit_2 :: "bool" where
  "pair_fill_partial_solve_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (Int64Array.undef_full out (2::int))) |-- (  \<lceil>((-10000) <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zabs a))\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p
  &&  (Int64Array.undef_full out (2::int))))))"

abbreviation pair_fill_partial_solve_wit_3_pure :: "bool" where
  "pair_fill_partial_solve_wit_3_pure \<equiv>
    (
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int).
      ((retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''g''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(retval_2 <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval_2)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval)\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int).
      ((b <= INT64_MAX) \<longrightarrow>
      (a <= INT64_MAX) \<longrightarrow>
      (b >= INT64_MIN) \<longrightarrow>
      (a >= INT64_MIN) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''g''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(1 <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval_2)\<rceil>\<^sub>p &&
  \<lceil>(retval_2 <= 10000)\<rceil>\<^sub>p)))))"

abbreviation pair_fill_partial_solve_wit_3_pure_split_goal_1 :: "bool" where
  "pair_fill_partial_solve_wit_3_pure_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int).
      ((b <= INT64_MAX) \<longrightarrow>
      (a <= INT64_MAX) \<longrightarrow>
      (b >= INT64_MIN) \<longrightarrow>
      (a >= INT64_MIN) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''g''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(1 <= retval)\<rceil>\<^sub>p))))"

abbreviation pair_fill_partial_solve_wit_3_pure_split_goal_2 :: "bool" where
  "pair_fill_partial_solve_wit_3_pure_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int).
      ((b <= INT64_MAX) \<longrightarrow>
      (a <= INT64_MAX) \<longrightarrow>
      (b >= INT64_MIN) \<longrightarrow>
      (a >= INT64_MIN) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''g''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(retval <= 10000)\<rceil>\<^sub>p))))"

abbreviation pair_fill_partial_solve_wit_3_pure_split_goal_3 :: "bool" where
  "pair_fill_partial_solve_wit_3_pure_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int).
      ((b <= INT64_MAX) \<longrightarrow>
      (a <= INT64_MAX) \<longrightarrow>
      (b >= INT64_MIN) \<longrightarrow>
      (a >= INT64_MIN) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''g''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(1 <= retval_2)\<rceil>\<^sub>p))))"

abbreviation pair_fill_partial_solve_wit_3_pure_split_goal_4 :: "bool" where
  "pair_fill_partial_solve_wit_3_pure_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int).
      ((b <= INT64_MAX) \<longrightarrow>
      (a <= INT64_MAX) \<longrightarrow>
      (b >= INT64_MIN) \<longrightarrow>
      (a >= INT64_MIN) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''g''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(retval_2 <= 10000)\<rceil>\<^sub>p))))"

abbreviation pair_fill_partial_solve_wit_3_aux :: "bool" where
  "pair_fill_partial_solve_wit_3_aux \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int).
      ((retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(1 <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval_2)\<rceil>\<^sub>p &&
  \<lceil>(retval_2 <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(retval_2 = (Zabs b))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zabs a))\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p
  &&  (Int64Array.undef_full out (2::int))))))"

abbreviation pair_fill_partial_solve_wit_3 :: "bool" where
  "pair_fill_partial_solve_wit_3 \<equiv>
    (pair_fill_partial_solve_wit_3_pure) \<longrightarrow> (pair_fill_partial_solve_wit_3_aux)"

abbreviation pair_fill_partial_solve_wit_4 :: "bool" where
  "pair_fill_partial_solve_wit_4 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (Int64Array.undef_full out (2::int))) |-- (  \<lceil>(retval_3 = (GcdValue retval retval_2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(retval_2 = (Zabs b))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zabs a))\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_seg out (1::int) (2::int))))))"

abbreviation pair_fill_partial_solve_wit_5 :: "bool" where
  "pair_fill_partial_solve_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (out::int) (retval::int) (retval_2::int) (retval_3::int).
      ((retval_3 = (GcdValue retval retval_2 :: int)) \<longrightarrow>
      (retval_2 = (Zabs b)) \<longrightarrow>
      (retval = (Zabs a)) \<longrightarrow>
      ((-10000) <= a) \<longrightarrow>
      (a <= 10000) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      ((-10000) <= b) \<longrightarrow>
      (b <= 10000) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))
  ** (Int64Array.undef_seg out (1::int) (2::int))) |-- (  \<lceil>(retval_3 = (GcdValue retval retval_2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(retval_2 = (Zabs b))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zabs a))\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= a)\<rceil>\<^sub>p &&
  \<lceil>(a <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (b \<div> retval_3))))))"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''start'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>((n ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''z''))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''y''))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''x''))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((Znth 0 values 0) + (Znth 1 values 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (Int64Array.undef_seg b (1::int) n)
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (Int64Array.undef_seg b ((1::int) + 1) n)
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (Int64Array.undef_seg b ((1::int) + 1) n)
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) ~= (-9223372036854775808))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (Int64Array.undef_seg b ((1::int) + 1) n)
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((Znth 0 values 0) + (Znth 1 values 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 2 values 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((Znth 0 values 0) + (Znth 2 values 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 1 values 0))
  ** (Int64Array.undef_seg b (1::int) n)
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>((x + z) ~= (-9223372036854775808))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j_id593::int. (((0 <= j_id593) & (j_id593 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id593 values 0)) & ((Znth j_id593 values 0) <= 10000)) & ((Znth j_id593 values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>((x + z) ~= (-9223372036854775808))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_19_split_goal_1 :: "bool" where
  "solver_safety_wit_19_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>((x + z) ~= (-9223372036854775808))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>((x + z) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (x + z))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j_id596::int. (((0 <= j_id596) & (j_id596 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id596 values 0)) & ((Znth j_id596 values 0) <= 10000)) & ((Znth j_id596 values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>((x + z) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (x + z))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_20_split_goal_1 :: "bool" where
  "solver_safety_wit_20_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>((x + z) <= 9223372036854775807)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20_split_goal_2 :: "bool" where
  "solver_safety_wit_20_split_goal_2 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>((-9223372036854775808) <= (x + z))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(((Znth 1 values 0) + (Znth 2 values 0)) ~= (-9223372036854775808))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(((Znth 1 values 0) + (Znth 2 values 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((Znth 1 values 0) + (Znth 2 values 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_26 :: "bool" where
  "solver_safety_wit_26 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.undef_seg b (((1::int) + 1) + 1) n)
  ** (store_int64 (b + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (-((Znth 0 values 0) + (Znth 1 values 0))))
  ** (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_27 :: "bool" where
  "solver_safety_wit_27 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  (Int64Array.seg b (0::int) ((1::int) + 1) ((y # ([] :: int list)) @ ((-(x + z)) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') z)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_28 :: "bool" where
  "solver_safety_wit_28 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (0::int) (Some (-((Znth 1 values 0) + (Znth 2 values 0))) :: (int option)) (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''z'') (Znth 2 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') (Znth 1 values 0))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') (Znth 0 values 0))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_29 :: "bool" where
  "solver_safety_wit_29 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_30 :: "bool" where
  "solver_safety_wit_30 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_31 :: "bool" where
  "solver_safety_wit_31 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_32 :: "bool" where
  "solver_safety_wit_32 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_33 :: "bool" where
  "solver_safety_wit_33 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_34 :: "bool" where
  "solver_safety_wit_34 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_35 :: "bool" where
  "solver_safety_wit_35 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_36 :: "bool" where
  "solver_safety_wit_36 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_37 :: "bool" where
  "solver_safety_wit_37 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>((i + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_38 :: "bool" where
  "solver_safety_wit_38 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_39 :: "bool" where
  "solver_safety_wit_39 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>((i + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_40 :: "bool" where
  "solver_safety_wit_40 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (IntArray.full a n values)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> start)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id620::int. (((0 <= i_id620) & (i_id620 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id620 values 0)) & ((Znth i_id620 values 0) <= 10000)) & ((Znth i_id620 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''start'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # PTR |-> b)
  ** (IntArray.full a n values)
  ** (Int64Array.undef_full b n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int).
      ((n <= INT_MAX) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i_id621::int. (((0 <= i_id621) & (i_id621 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id621 values 0)) & ((Znth i_id621 values 0) <= 10000)) & ((Znth i_id621 values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(3 <= n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      ((n <= INT_MAX) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (3 <= n)))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_seg b (1::int) n (replace_Znth ((2::int) - 1) (Some (Znth 1 values 0) :: (int option)) (repeat_Z (None :: (int option)) (n - 1) :: ((int option) list)) :: ((int option) list)))
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 1 values 0))
  ** (IntArray.full a n values)) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 values 0) = (Znth 0 values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 1 values 0) = (Znth 1 values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 2 values 0) = (Znth 2 values 0))\<rceil>\<^sub>p &&
  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(((Znth 0 values 0) + (Znth 2 values 0)) ~= 0)\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) ((Znth 1 values 0) # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) ((Znth 1 values 0) # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int).
      (((Znth 1 values 0) <= INT64_MAX) \<longrightarrow>
      ((Znth 1 values 0) >= INT64_MIN) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i_id625::int. (((0 <= i_id625) & (i_id625 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id625 values 0)) & ((Znth i_id625 values 0) <= 10000)) & ((Znth i_id625 values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_seg b (1::int) n (replace_Znth ((2::int) - 1) (Some (Znth 1 values 0) :: (int option)) (repeat_Z (None :: (int option)) (n - 1) :: ((int option) list)) :: ((int option) list)))
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 1 values 0))) |-- (  (Int64Array.seg b (0::int) (1::int) ((Znth 1 values 0) # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) ((Znth 1 values 0) # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n))))))"

abbreviation solver_entail_wit_2_split_goal_spatial :: "bool" where
  "solver_entail_wit_2_split_goal_spatial \<equiv>
    (\<forall> (values::(int list)) (n::int) (b::int).
      (((Znth 1 values 0) <= INT64_MAX) \<longrightarrow>
      ((Znth 1 values 0) >= INT64_MIN) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_seg b (1::int) n (replace_Znth ((2::int) - 1) (Some (Znth 1 values 0) :: (int option)) (repeat_Z (None :: (int option)) (n - 1) :: ((int option) list)) :: ((int option) list)))
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 1 values 0))) |-- (  (Int64Array.seg b (0::int) (1::int) ((Znth 1 values 0) # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) ((Znth 1 values 0) # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)))))"

abbreviation solver_entail_wit_3_1 :: "bool" where
  "solver_entail_wit_3_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.undef_seg b (((1::int) + 1) + 1) n)
  ** (store_int64 (b + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (-((Znth 0 values 0) + (Znth 1 values 0))))
  ** (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)) |-- (  EX written::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((3::int) = 3)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (3 % 2))\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (3::int) values :: (int list)) written (((10000::int) * 3) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (3::int) written)
  ** (Int64Array.undef_seg b (3::int) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int).
      (((Znth 2 values 0) <= INT64_MAX) \<longrightarrow>
      ((-((Znth 0 values 0) + (Znth 1 values 0))) <= INT64_MAX) \<longrightarrow>
      ((Znth 2 values 0) >= INT64_MIN) \<longrightarrow>
      ((-((Znth 0 values 0) + (Znth 1 values 0))) >= INT64_MIN) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i_id629::int. (((0 <= i_id629) & (i_id629 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id629 values 0)) & ((Znth i_id629 values 0) <= 10000)) & ((Znth i_id629 values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (-((Znth 0 values 0) + (Znth 1 values 0))))
  ** (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))) |-- (  EX written::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id630::int. (((0 <= j_id630) & (j_id630 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id630 values 0)) & ((Znth j_id630 values 0) <= 10000)) & ((Znth j_id630 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (3 % 2))\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (3::int) values :: (int list)) written (((10000::int) * 3) \<div> 3))\<rceil>\<^sub>p
  &&  (Int64Array.seg b (0::int) (3::int) written))))))"

abbreviation solver_entail_wit_3_2 :: "bool" where
  "solver_entail_wit_3_2 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  (Int64Array.seg b (0::int) ((1::int) + 1) ((y # ([] :: int list)) @ ((-(x + z)) # ([] :: int list))))
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  EX written::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id632::int. (((0 <= j_id632) & (j_id632 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id632 values 0)) & ((Znth j_id632 values 0) <= 10000)) & ((Znth j_id632 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((3::int) = 3)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (3 % 2))\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (3::int) values :: (int list)) written (((10000::int) * 3) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (3::int) written)
  ** (Int64Array.undef_seg b (3::int) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j_id633::int. (((0 <= j_id633) & (j_id633 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id633 values 0)) & ((Znth j_id633 values 0) <= 10000)) & ((Znth j_id633 values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  (Int64Array.seg b (0::int) ((1::int) + 1) ((y # ([] :: int list)) @ ((-(x + z)) # ([] :: int list))))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))) |-- (  EX written::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id634::int. (((0 <= j_id634) & (j_id634 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id634 values 0)) & ((Znth j_id634 values 0) <= 10000)) & ((Znth j_id634 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (3 % 2))\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (3::int) values :: (int list)) written (((10000::int) * 3) \<div> 3))\<rceil>\<^sub>p
  &&  (Int64Array.seg b (0::int) (3::int) written))))))"

abbreviation solver_entail_wit_3_3 :: "bool" where
  "solver_entail_wit_3_3 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (0::int) (Some (-((Znth 1 values 0) + (Znth 2 values 0))) :: (int option)) (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)) |-- (  EX written::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((3::int) = 3)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (3 % 2))\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (3::int) values :: (int list)) written (((10000::int) * 3) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (3::int) written)
  ** (Int64Array.undef_seg b (3::int) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i_id637::int. (((0 <= i_id637) & (i_id637 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id637 values 0)) & ((Znth i_id637 values 0) <= 10000)) & ((Znth i_id637 values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (0::int) (Some (-((Znth 1 values 0) + (Znth 2 values 0))) :: (int option)) (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))) |-- (  EX written::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id638::int. (((0 <= j_id638) & (j_id638 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id638 values 0)) & ((Znth j_id638 values 0) <= 10000)) & ((Znth j_id638 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 3)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (3 % 2))\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (3::int) values :: (int list)) written (((10000::int) * 3) \<div> 3))\<rceil>\<^sub>p
  &&  (Int64Array.seg b (0::int) (3::int) written)
  ** (Int64Array.undef_seg b (3::int) n))))))"

abbreviation solver_entail_wit_3_4 :: "bool" where
  "solver_entail_wit_3_4 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) = 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  EX written::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (0 % 2))\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (0::int) values :: (int list)) written (((10000::int) * 0) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (0::int) written)
  ** (Int64Array.undef_seg b (0::int) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i_id641::int. (((0 <= i_id641) & (i_id641 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id641 values 0)) & ((Znth i_id641 values 0) <= 10000)) & ((Znth i_id641 values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(OutputPrefix (sublist (0::int) (0::int) values :: (int list)) ([] :: int list) (((10000::int) * 0) \<div> 3))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_4_split_goal_1 :: "bool" where
  "solver_entail_wit_3_4_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) (0::int) values :: (int list)) ([] :: int list) (((10000::int) * 0) \<div> 3))))"

abbreviation solver_entail_wit_4_1 :: "bool" where
  "solver_entail_wit_4_1 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (OutputPrefix (sublist (0::int) start values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) start written)
  ** (Int64Array.undef_seg b start n)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id644::int. (((0 <= j_id644) & (j_id644 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id644 values 0)) & ((Znth j_id644 values 0) <= 10000)) & ((Znth j_id644 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((start - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) start values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) start written_2)
  ** (Int64Array.undef_seg b start n)))))"

abbreviation solver_entail_wit_4_2 :: "bool" where
  "solver_entail_wit_4_2 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (OutputPrefix (sublist (0::int) start values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) start written)
  ** (Int64Array.undef_seg b start n)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id646::int. (((0 <= j_id646) & (j_id646 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id646 values 0)) & ((Znth j_id646 values 0) <= 10000)) & ((Znth j_id646 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((start - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) start values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) start written_2)
  ** (Int64Array.undef_seg b start n)))))"

abbreviation solver_entail_wit_5_1 :: "bool" where
  "solver_entail_wit_5_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id648::int. (((0 <= j_id648) & (j_id648 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id648 values 0)) & ((Znth j_id648 values 0) <= 10000)) & ((Znth j_id648 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written_2)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j_id649::int. (((0 <= j_id649) & (j_id649 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id649 values 0)) & ((Znth j_id649 values 0) <= 10000)) & ((Znth j_id649 values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.undef_seg b i n)) |-- (  (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n))))))"

abbreviation solver_entail_wit_5_1_split_goal_spatial :: "bool" where
  "solver_entail_wit_5_1_split_goal_spatial \<equiv>
    (\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.undef_seg b i n)) |-- (  (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))"

abbreviation solver_entail_wit_5_2 :: "bool" where
  "solver_entail_wit_5_2 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id652::int. (((0 <= j_id652) & (j_id652 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id652 values 0)) & ((Znth j_id652 values 0) <= 10000)) & ((Znth j_id652 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written_2)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j_id653::int. (((0 <= j_id653) & (j_id653 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id653 values 0)) & ((Znth j_id653 values 0) <= 10000)) & ((Znth j_id653 values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.undef_seg b i n)) |-- (  (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n))))))"

abbreviation solver_entail_wit_5_2_split_goal_spatial :: "bool" where
  "solver_entail_wit_5_2_split_goal_spatial \<equiv>
    (\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.undef_seg b i n)) |-- (  (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))"

abbreviation solver_entail_wit_6_1 :: "bool" where
  "solver_entail_wit_6_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id656::int. (((0 <= j_id656) & (j_id656 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id656 values 0)) & ((Znth j_id656 values 0) <= 10000)) & ((Znth j_id656 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= (i + 2))\<rceil>\<^sub>p &&
  \<lceil>((i + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>((((i + 2) - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (i + 2) values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (i + 2) written_2)
  ** (Int64Array.undef_seg b (i + 2) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j_id657::int. (((0 <= j_id657) & (j_id657 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id657 values 0)) & ((Znth j_id657 values 0) <= 10000)) & ((Znth j_id657 values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (Int64Array.seg b (0::int) i written)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id658::int. (((0 <= j_id658) & (j_id658 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id658 values 0)) & ((Znth j_id658 values 0) <= 10000)) & ((Znth j_id658 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= (i + 2))\<rceil>\<^sub>p &&
  \<lceil>((i + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>((((i + 2) - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (i + 2) values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (Int64Array.seg b (0::int) (i + 2) written_2))))))"

abbreviation solver_entail_wit_6_2 :: "bool" where
  "solver_entail_wit_6_2 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id660::int. (((0 <= j_id660) & (j_id660 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id660 values 0)) & ((Znth j_id660 values 0) <= 10000)) & ((Znth j_id660 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= (i + 2))\<rceil>\<^sub>p &&
  \<lceil>((i + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>((((i + 2) - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (i + 2) values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (i + 2) written_2)
  ** (Int64Array.undef_seg b (i + 2) n)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int) (pair_out::(int list)).
      ((OutputPrefix ((Znth i values 0) # ((Znth (i + 1) values 0) # ([] :: int list))) pair_out (0::int)) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j_id661::int. (((0 <= j_id661) & (j_id661 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id661 values 0)) & ((Znth j_id661 values 0) <= 10000)) & ((Znth j_id661 values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int) pair_out)
  ** (Int64Array.seg b (0::int) i written)) |-- (  EX written_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id662::int. (((0 <= j_id662) & (j_id662 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id662 values 0)) & ((Znth j_id662 values 0) <= 10000)) & ((Znth j_id662 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= (i + 2))\<rceil>\<^sub>p &&
  \<lceil>((i + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>((((i + 2) - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) (i + 2) values :: (int list)) written_2 ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (Int64Array.seg b (0::int) (i + 2) written_2))))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  EX out::(int list).
  \<lceil>(Spec values out)\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.full b n out)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j_id664::int. (((0 <= j_id664) & (j_id664 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id664 values 0)) & ((Znth j_id664 values 0) <= 10000)) & ((Znth j_id664 values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  EX out::(int list).
  \<lceil>(Spec values out)\<rceil>\<^sub>p
  &&  (Int64Array.full b n out))))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  EX out::(int list).
  \<lceil>(Spec values out)\<rceil>\<^sub>p
  &&  (IntArray.full a n values)
  ** (Int64Array.full b n out)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j_id666::int. (((0 <= j_id666) & (j_id666 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id666 values 0)) & ((Znth j_id666 values 0) <= 10000)) & ((Znth j_id666 values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b i n)) |-- (  EX out::(int list).
  \<lceil>(Spec values out)\<rceil>\<^sub>p
  &&  (Int64Array.full b n out))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id668::int. (((0 <= i_id668) & (i_id668 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id668 values 0)) & ((Znth i_id668 values 0) <= 10000)) & ((Znth i_id668 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  ((a + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 2 values 0))
  ** (IntArray.missing_i a (2::int) (0::int) n values)
  ** (Int64Array.undef_full b n)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id670::int. (((0 <= i_id670) & (i_id670 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id670 values 0)) & ((Znth i_id670 values 0) <= 10000)) & ((Znth i_id670 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  ((a + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 1 values 0))
  ** (IntArray.missing_i a (1::int) (0::int) n values)
  ** (Int64Array.undef_full b n)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id672::int. (((0 <= i_id672) & (i_id672 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id672 values 0)) & ((Znth i_id672 values 0) <= 10000)) & ((Znth i_id672 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  ((a + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 values 0))
  ** (IntArray.missing_i a (0::int) (0::int) n values)
  ** (Int64Array.undef_full b n)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id674::int. (((0 <= i_id674) & (i_id674 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id674 values 0)) & ((Znth i_id674 values 0) <= 10000)) & ((Znth i_id674 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_seg b (1::int) n)
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (Int64Array.undef_seg b (1::int) n)
  ** (IntArray.full a n values)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id676::int. (((0 <= i_id676) & (i_id676 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id676 values 0)) & ((Znth i_id676 values 0) <= 10000)) & ((Znth i_id676 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_seg b ((1::int) + 1) n)
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_6 :: "bool" where
  "solver_partial_solve_wit_6 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 1 values 0)) ~= 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (Int64Array.undef_seg b ((1::int) + 1) n)
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id678::int. (((0 <= i_id678) & (i_id678 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id678 values 0)) & ((Znth i_id678 values 0) <= 10000)) & ((Znth i_id678 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_missing_i b (2::int) ((1::int) + 1) n)
  ** (store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 2 values 0))
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_7 :: "bool" where
  "solver_partial_solve_wit_7 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 2 values 0)) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id680::int. (((0 <= i_id680) & (i_id680 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id680 values 0)) & ((Znth i_id680 values 0) <= 10000)) & ((Znth i_id680 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_seg b (1::int) n)
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_8 :: "bool" where
  "solver_partial_solve_wit_8 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 1 values 0))
  ** (Int64Array.undef_seg b (1::int) n)
  ** (IntArray.full a n values)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 2 values 0)) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id682::int. (((0 <= i_id682) & (i_id682 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id682 values 0)) & ((Znth i_id682 values 0) <= 10000)) & ((Znth i_id682 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_missing_i b (2::int) (1::int) n)
  ** (store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth 1 values 0))
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_9 :: "bool" where
  "solver_partial_solve_wit_9 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (start::int) (x::int) (y::int) (z::int).
      ((start = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (x = (Znth 0 values 0)) \<longrightarrow>
      (y = (Znth 1 values 0)) \<longrightarrow>
      (z = (Znth 2 values 0)) \<longrightarrow>
      ((x + y) = 0) \<longrightarrow>
      ((x + z) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (1::int) (2::int))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)) |-- (  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id684::int. (((0 <= j_id684) & (j_id684 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id684 values 0)) & ((Znth j_id684 values 0) <= 10000)) & ((Znth j_id684 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(x = (Znth 0 values 0))\<rceil>\<^sub>p &&
  \<lceil>(y = (Znth 1 values 0))\<rceil>\<^sub>p &&
  \<lceil>(z = (Znth 2 values 0))\<rceil>\<^sub>p &&
  \<lceil>((x + y) = 0)\<rceil>\<^sub>p &&
  \<lceil>((x + z) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) (1::int) (y # ([] :: int list)))
  ** (Int64Array.seg b (2::int) (3::int) (y # ([] :: int list)))
  ** (Int64Array.undef_seg b (3::int) n)))))"

abbreviation solver_partial_solve_wit_10 :: "bool" where
  "solver_partial_solve_wit_10 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.undef_full b n)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 2 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id686::int. (((0 <= i_id686) & (i_id686 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id686 values 0)) & ((Znth i_id686 values 0) <= 10000)) & ((Znth i_id686 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_missing_i b (1::int) (0::int) n)
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_11 :: "bool" where
  "solver_partial_solve_wit_11 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 2 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id688::int. (((0 <= i_id688) & (i_id688 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id688 values 0)) & ((Znth i_id688 values 0) <= 10000)) & ((Znth i_id688 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.mixed_missing_i b (2::int) (0::int) n (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_12 :: "bool" where
  "solver_partial_solve_wit_12 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int).
      ((((Znth 0 values 0) + (Znth 2 values 0)) = 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((n % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_full b n (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)) |-- (  \<lceil>(((Znth 0 values 0) + (Znth 2 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(((Znth 0 values 0) + (Znth 1 values 0)) = 0)\<rceil>\<^sub>p &&
  \<lceil>(3 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id690::int. (((0 <= i_id690) & (i_id690 < n)) \<longrightarrow> ((((-10000) <= (Znth i_id690 values 0)) & ((Znth i_id690 values 0) <= 10000)) & ((Znth i_id690 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((n % 2) ~= 0)\<rceil>\<^sub>p
  &&  (undef_store_int64 (b + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.mixed_missing_i b (0::int) (0::int) n (replace_Znth (2::int) (Some (Znth 0 values 0) :: (int option)) (replace_Znth (1::int) (Some (Znth 0 values 0) :: (int option)) (repeat_Z (None :: (int option)) n :: ((int option) list)) :: ((int option) list)) :: ((int option) list)))
  ** (IntArray.full a n values)))))"

abbreviation solver_partial_solve_wit_13 :: "bool" where
  "solver_partial_solve_wit_13 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id692::int. (((0 <= j_id692) & (j_id692 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id692 values 0)) & ((Znth j_id692 values 0) <= 10000)) & ((Znth j_id692 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i values 0))
  ** (IntArray.missing_i a i (0::int) n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))"

abbreviation solver_partial_solve_wit_14 :: "bool" where
  "solver_partial_solve_wit_14 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id694::int. (((0 <= j_id694) & (j_id694 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id694 values 0)) & ((Znth j_id694 values 0) <= 10000)) & ((Znth j_id694 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  ((a + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i + 1) values 0))
  ** (IntArray.missing_i a (i + 1) (0::int) n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))"

abbreviation solver_partial_solve_wit_15 :: "bool" where
  "solver_partial_solve_wit_15 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id696::int. (((0 <= j_id696) & (j_id696 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id696 values 0)) & ((Znth j_id696 values 0) <= 10000)) & ((Znth j_id696 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i values 0))
  ** (IntArray.missing_i a i (0::int) n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))"

abbreviation solver_partial_solve_wit_16 :: "bool" where
  "solver_partial_solve_wit_16 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id698::int. (((0 <= j_id698) & (j_id698 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id698 values 0)) & ((Znth j_id698 values 0) <= 10000)) & ((Znth j_id698 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  ((a + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i + 1) values 0))
  ** (IntArray.missing_i a (i + 1) (0::int) n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)))))"

abbreviation solver_partial_solve_wit_17 :: "bool" where
  "solver_partial_solve_wit_17 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>((-10000) <= (Znth i values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth i values 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>((Znth i values 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= (Znth (i + 1) values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (i + 1) values 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i + 1) values 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id700::int. (((0 <= j_id700) & (j_id700 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id700 values 0)) & ((Znth j_id700 values 0) <= 10000)) & ((Znth j_id700 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)))))"

abbreviation solver_partial_solve_wit_18 :: "bool" where
  "solver_partial_solve_wit_18 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (b::int) (written::(int list)) (start::int) (i::int).
      ((2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      ((n % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (Int64Array.undef_seg b (i + 2) n)) |-- (  \<lceil>((-10000) <= (Znth i values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth i values 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>((Znth i values 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((-10000) <= (Znth (i + 1) values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (i + 1) values 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i + 1) values 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id702::int. (((0 <= j_id702) & (j_id702 < n)) \<longrightarrow> ((((-10000) <= (Znth j_id702 values 0)) & ((Znth j_id702 values 0) <= 10000)) & ((Znth j_id702 values 0) ~= 0))))\<rceil>\<^sub>p &&
  \<lceil>(start = 3)\<rceil>\<^sub>p &&
  \<lceil>(0 <= start)\<rceil>\<^sub>p &&
  \<lceil>(start <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((n % 2) = (start % 2))\<rceil>\<^sub>p &&
  \<lceil>(((i - start) % 2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(OutputPrefix (sublist (0::int) i values :: (int list)) written ((10000 * start) \<div> 3))\<rceil>\<^sub>p
  &&  (Int64Array.undef_full (b + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (2::int))
  ** (IntArray.full a n values)
  ** (Int64Array.seg b (0::int) i written)
  ** (Int64Array.undef_seg b (i + 2) n)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Int64Array.mixed_missing_i", "Int64Array.undef_missing_i", "IntArray.missing_i", "Spec", "Int64Array.mixed_seg", "sublist", "None", "repeat_Z", "Some", "replace_Znth", "Int64Array.mixed_full", "Int64Array.seg", "INT_MIN", "INT_MAX", "IntArray.full", "Zlength", "INT64_MIN", "INT64_MAX", "Int64Array.full", "OutputPrefix", "Int64Array.undef_seg", "Int64Array.undef_full", "GcdValue", "Zabs"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P047_1582D_vupsen_pupsen_and_0_goal_Operations 
+
  assumes proof_of_llabs_safety_wit_1: "llabs_safety_wit_1"
  and proof_of_llabs_safety_wit_2: "llabs_safety_wit_2"
  and proof_of_llabs_return_wit_1: "llabs_return_wit_1"
  and proof_of_llabs_return_wit_2: "llabs_return_wit_2"
  and proof_of_gcdll_safety_wit_1: "gcdll_safety_wit_1"
  and proof_of_gcdll_safety_wit_2: "gcdll_safety_wit_2"
  and proof_of_gcdll_safety_wit_3: "gcdll_safety_wit_3"
  and proof_of_gcdll_entail_wit_1: "gcdll_entail_wit_1"
  and proof_of_gcdll_entail_wit_2: "gcdll_entail_wit_2"
  and proof_of_gcdll_return_wit_1: "gcdll_return_wit_1"
  and proof_of_pair_fill_safety_wit_1: "pair_fill_safety_wit_1"
  and proof_of_pair_fill_safety_wit_2: "pair_fill_safety_wit_2"
  and proof_of_pair_fill_safety_wit_3: "pair_fill_safety_wit_3"
  and proof_of_pair_fill_safety_wit_4: "pair_fill_safety_wit_4"
  and proof_of_pair_fill_safety_wit_5: "pair_fill_safety_wit_5"
  and proof_of_pair_fill_return_wit_1: "pair_fill_return_wit_1"
  and proof_of_pair_fill_partial_solve_wit_1: "pair_fill_partial_solve_wit_1"
  and proof_of_pair_fill_partial_solve_wit_2: "pair_fill_partial_solve_wit_2"
  and proof_of_pair_fill_partial_solve_wit_3_pure: "pair_fill_partial_solve_wit_3_pure"
  and proof_of_pair_fill_partial_solve_wit_3: "pair_fill_partial_solve_wit_3"
  and proof_of_pair_fill_partial_solve_wit_4: "pair_fill_partial_solve_wit_4"
  and proof_of_pair_fill_partial_solve_wit_5: "pair_fill_partial_solve_wit_5"
  and proof_of_solver_safety_wit_1: "solver_safety_wit_1"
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
  and proof_of_solver_safety_wit_12: "solver_safety_wit_12"
  and proof_of_solver_safety_wit_13: "solver_safety_wit_13"
  and proof_of_solver_safety_wit_14: "solver_safety_wit_14"
  and proof_of_solver_safety_wit_15: "solver_safety_wit_15"
  and proof_of_solver_safety_wit_16: "solver_safety_wit_16"
  and proof_of_solver_safety_wit_17: "solver_safety_wit_17"
  and proof_of_solver_safety_wit_18: "solver_safety_wit_18"
  and proof_of_solver_safety_wit_19: "solver_safety_wit_19"
  and proof_of_solver_safety_wit_20: "solver_safety_wit_20"
  and proof_of_solver_safety_wit_21: "solver_safety_wit_21"
  and proof_of_solver_safety_wit_22: "solver_safety_wit_22"
  and proof_of_solver_safety_wit_23: "solver_safety_wit_23"
  and proof_of_solver_safety_wit_24: "solver_safety_wit_24"
  and proof_of_solver_safety_wit_25: "solver_safety_wit_25"
  and proof_of_solver_safety_wit_26: "solver_safety_wit_26"
  and proof_of_solver_safety_wit_27: "solver_safety_wit_27"
  and proof_of_solver_safety_wit_28: "solver_safety_wit_28"
  and proof_of_solver_safety_wit_29: "solver_safety_wit_29"
  and proof_of_solver_safety_wit_30: "solver_safety_wit_30"
  and proof_of_solver_safety_wit_31: "solver_safety_wit_31"
  and proof_of_solver_safety_wit_32: "solver_safety_wit_32"
  and proof_of_solver_safety_wit_33: "solver_safety_wit_33"
  and proof_of_solver_safety_wit_34: "solver_safety_wit_34"
  and proof_of_solver_safety_wit_35: "solver_safety_wit_35"
  and proof_of_solver_safety_wit_36: "solver_safety_wit_36"
  and proof_of_solver_safety_wit_37: "solver_safety_wit_37"
  and proof_of_solver_safety_wit_38: "solver_safety_wit_38"
  and proof_of_solver_safety_wit_39: "solver_safety_wit_39"
  and proof_of_solver_safety_wit_40: "solver_safety_wit_40"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3_1: "solver_entail_wit_3_1"
  and proof_of_solver_entail_wit_3_2: "solver_entail_wit_3_2"
  and proof_of_solver_entail_wit_3_3: "solver_entail_wit_3_3"
  and proof_of_solver_entail_wit_3_4: "solver_entail_wit_3_4"
  and proof_of_solver_entail_wit_4_1: "solver_entail_wit_4_1"
  and proof_of_solver_entail_wit_4_2: "solver_entail_wit_4_2"
  and proof_of_solver_entail_wit_5_1: "solver_entail_wit_5_1"
  and proof_of_solver_entail_wit_5_2: "solver_entail_wit_5_2"
  and proof_of_solver_entail_wit_6_1: "solver_entail_wit_6_1"
  and proof_of_solver_entail_wit_6_2: "solver_entail_wit_6_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"
  and proof_of_solver_partial_solve_wit_5: "solver_partial_solve_wit_5"
  and proof_of_solver_partial_solve_wit_6: "solver_partial_solve_wit_6"
  and proof_of_solver_partial_solve_wit_7: "solver_partial_solve_wit_7"
  and proof_of_solver_partial_solve_wit_8: "solver_partial_solve_wit_8"
  and proof_of_solver_partial_solve_wit_9: "solver_partial_solve_wit_9"
  and proof_of_solver_partial_solve_wit_10: "solver_partial_solve_wit_10"
  and proof_of_solver_partial_solve_wit_11: "solver_partial_solve_wit_11"
  and proof_of_solver_partial_solve_wit_12: "solver_partial_solve_wit_12"
  and proof_of_solver_partial_solve_wit_13: "solver_partial_solve_wit_13"
  and proof_of_solver_partial_solve_wit_14: "solver_partial_solve_wit_14"
  and proof_of_solver_partial_solve_wit_15: "solver_partial_solve_wit_15"
  and proof_of_solver_partial_solve_wit_16: "solver_partial_solve_wit_16"
  and proof_of_solver_partial_solve_wit_17: "solver_partial_solve_wit_17"
  and proof_of_solver_partial_solve_wit_18: "solver_partial_solve_wit_18"

end
