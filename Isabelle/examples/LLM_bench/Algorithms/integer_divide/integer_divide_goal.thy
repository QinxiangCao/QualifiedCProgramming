theory integer_divide_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "integer_divide_lib"
begin

named_theorems integer_divide_goal_vc_proofs "Primary VC proofs"

locale integer_divide_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation divide_safety_wit_1 :: "bool" where
  "divide_safety_wit_1 \<equiv>
    (\<forall> (original::int) (n::int) (p::int).
      ((n = original) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (IntArray.undef_full p original)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_2 :: "bool" where
  "divide_safety_wit_2 \<equiv>
    (\<forall> (original::int) (n::int) (p::int).
      ((n = original) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (IntArray.undef_full p original)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_3 :: "bool" where
  "divide_safety_wit_3 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>((n ~= (INT_MIN)) | (i ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_4 :: "bool" where
  "divide_safety_wit_4 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>((n ~= (INT_MIN)) | (i ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_5 :: "bool" where
  "divide_safety_wit_5 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_6 :: "bool" where
  "divide_safety_wit_6 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_7 :: "bool" where
  "divide_safety_wit_7 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>((cnt + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (cnt + 1))\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_8 :: "bool" where
  "divide_safety_wit_8 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_9 :: "bool" where
  "divide_safety_wit_9 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>((cnt + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (cnt + 1))\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_10 :: "bool" where
  "divide_safety_wit_10 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_11 :: "bool" where
  "divide_safety_wit_11 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.seg p (1::int) ((1 + cnt) + 1) (factors @ (i # ([] :: int list))))
  ** (IntArray.undef_seg p ((1 + cnt) + 1) original)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> (cnt + 1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))) |-- (  \<lceil>((n ~= (INT_MIN)) | (i ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_12 :: "bool" where
  "divide_safety_wit_12 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.seg p (1::int) ((1 + cnt) + 1) (factors @ (i # ([] :: int list))))
  ** (IntArray.undef_seg p ((1 + cnt) + 1) original)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> (cnt + 1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))) |-- (  \<lceil>((n ~= (INT_MIN)) | (i ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_13 :: "bool" where
  "divide_safety_wit_13 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_14 :: "bool" where
  "divide_safety_wit_14 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_15 :: "bool" where
  "divide_safety_wit_15 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_16 :: "bool" where
  "divide_safety_wit_16 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((n = 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_17 :: "bool" where
  "divide_safety_wit_17 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i < INT_MAX) \<longrightarrow>
      (cnt <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (cnt >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation divide_safety_wit_18 :: "bool" where
  "divide_safety_wit_18 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i < INT_MAX) \<longrightarrow>
      (cnt <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (cnt >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation divide_entail_wit_1 :: "bool" where
  "divide_entail_wit_1 \<equiv>
    (
(\<forall> (original::int) (n::int) (p::int).
      ((n = original) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      ((  (IntArray.undef_full p original)) |-- (  EX factors::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (original + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors) = 0)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors n (2::int))\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) ((1::int) + 0) factors)
  ** (IntArray.undef_seg p ((1::int) + 0) original)))))) \<or>
(
(\<forall> (original::int) (n::int) (p::int).
      ((n = original) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      ((  (IntArray.undef_full p original)) |-- (  EX factors::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (original + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors) = 0)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors n (2::int))\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) ((1::int) + 0) factors)
  ** (IntArray.undef_seg p ((1::int) + 0) original))))))"

abbreviation divide_entail_wit_2 :: "bool" where
  "divide_entail_wit_2 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i <= n) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (i <= (original + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  EX factors_2::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = cnt)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 n i)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors_2)
  ** (IntArray.undef_seg p (1 + cnt) original)))))"

abbreviation divide_entail_wit_3_1 :: "bool" where
  "divide_entail_wit_3_1 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  (\<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((n % i) = 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(n = 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors) = cnt)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors n i)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original))
  ||
  (EX factors_2::(int list). EX n_2::int. EX i_2::int. EX cnt_2::int.
  \<lceil>((cnt_2 + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n_2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i_2 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n_2 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((n_2 % i_2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n_2)\<rceil>\<^sub>p &&
  \<lceil>(n_2 <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= original)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= n_2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt_2)\<rceil>\<^sub>p &&
  \<lceil>(cnt_2 < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = cnt_2)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 n_2 i_2)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt_2)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n_2)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt_2) factors_2)
  ** (IntArray.undef_seg p (1 + cnt_2) original))))))"

abbreviation divide_entail_wit_3_2 :: "bool" where
  "divide_entail_wit_3_2 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  (EX factors_2::(int list). EX n_2::int. EX i_2::int. EX cnt_2::int.
  \<lceil>((cnt_2 + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n_2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i_2 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n_2 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((n_2 % i_2) = 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n_2)\<rceil>\<^sub>p &&
  \<lceil>(n_2 <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= original)\<rceil>\<^sub>p &&
  \<lceil>(n_2 = 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt_2)\<rceil>\<^sub>p &&
  \<lceil>(cnt_2 < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = cnt_2)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 n_2 i_2)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt_2)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n_2)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt_2) factors_2)
  ** (IntArray.undef_seg p (1 + cnt_2) original))
  ||
  (\<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((n % i) = 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors) = cnt)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors n i)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original))))))"

abbreviation divide_entail_wit_4_1 :: "bool" where
  "divide_entail_wit_4_1 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.seg p (1::int) ((1 + cnt) + 1) (factors @ (i # ([] :: int list))))
  ** (IntArray.undef_seg p ((1 + cnt) + 1) original)
  ** (IntArray.undef_seg p (0::int) (1::int))) |-- (  (EX factors_2::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n \<div> i))\<rceil>\<^sub>p &&
  \<lceil>((n \<div> i) <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>((n \<div> i) = 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 (n \<div> i) i)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + (cnt + 1)) factors_2)
  ** (IntArray.undef_seg p (1 + (cnt + 1)) original))
  ||
  (EX factors_2::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n \<div> i))\<rceil>\<^sub>p &&
  \<lceil>((n \<div> i) <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n \<div> i))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 (n \<div> i) i)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + (cnt + 1)) factors_2)
  ** (IntArray.undef_seg p (1 + (cnt + 1)) original))))))"

abbreviation divide_entail_wit_4_2 :: "bool" where
  "divide_entail_wit_4_2 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.seg p (1::int) ((1 + cnt) + 1) (factors @ (i # ([] :: int list))))
  ** (IntArray.undef_seg p ((1 + cnt) + 1) original)
  ** (IntArray.undef_seg p (0::int) (1::int))) |-- (  (EX factors_2::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n \<div> i))\<rceil>\<^sub>p &&
  \<lceil>((n \<div> i) <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>((n \<div> i) = 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 (n \<div> i) i)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + (cnt + 1)) factors_2)
  ** (IntArray.undef_seg p (1 + (cnt + 1)) original))
  ||
  (EX factors_2::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n \<div> i))\<rceil>\<^sub>p &&
  \<lceil>((n \<div> i) <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n \<div> i))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 (n \<div> i) i)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + (cnt + 1)) factors_2)
  ** (IntArray.undef_seg p (1 + (cnt + 1)) original))))))"

abbreviation divide_entail_wit_5 :: "bool" where
  "divide_entail_wit_5 \<equiv>
    (
(\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>(i < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(cnt <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(cnt >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n ~= 1)\<rceil>\<^sub>p &&
  \<lceil>((n % i) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors) = cnt)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors n i)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)))))) \<or>
(
(\<forall> (original::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((cnt <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (cnt >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(i < INT_MAX)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation divide_entail_wit_5_split_goal_1 :: "bool" where
  "divide_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (original::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((cnt <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (cnt >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      (i < INT_MAX)))"

abbreviation divide_entail_wit_6 :: "bool" where
  "divide_entail_wit_6 \<equiv>
    (
(\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i < INT_MAX) \<longrightarrow>
      (cnt <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (cnt >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  EX factors_2::(int list).
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (original + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors_2) = cnt)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors_2 n (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors_2)
  ** (IntArray.undef_seg p (1 + cnt) original)))))) \<or>
(
(\<forall> (original::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i < INT_MAX) \<longrightarrow>
      (cnt <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (cnt >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(FactorizationProgress original factors n (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation divide_entail_wit_6_split_goal_1 :: "bool" where
  "divide_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (original::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i < INT_MAX) \<longrightarrow>
      (cnt <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (cnt >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (n ~= 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      (FactorizationProgress original factors n (i + 1))))"

abbreviation divide_return_wit_1 :: "bool" where
  "divide_return_wit_1 \<equiv>
    (
(\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i > n) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (i <= (original + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  EX factors_2::(int list).
  \<lceil>(PrimeFactorization original factors_2)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + (Zlength factors_2)) factors_2)
  ** (IntArray.undef_seg p (1 + (Zlength factors_2)) original)))))) \<or>
(
(\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((i > n) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (i <= (original + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  EX factors_2::(int list).
  \<lceil>(PrimeFactorization original factors_2)\<rceil>\<^sub>p
  &&  (IntArray.seg p (1::int) (1 + (Zlength factors_2)) factors_2)
  ** (IntArray.undef_seg p (1 + (Zlength factors_2)) original))))))"

abbreviation divide_return_wit_2 :: "bool" where
  "divide_return_wit_2 \<equiv>
    (
(\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((n = 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  EX factors_2::(int list).
  \<lceil>(PrimeFactorization original factors_2)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + (Zlength factors_2)) factors_2)
  ** (IntArray.undef_seg p (1 + (Zlength factors_2)) original)))))) \<or>
(
(\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      ((n = 1) \<longrightarrow>
      ((n % i) ~= 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  EX factors_2::(int list).
  \<lceil>(PrimeFactorization original factors_2)\<rceil>\<^sub>p
  &&  (IntArray.seg p (1::int) (1 + (Zlength factors_2)) factors_2)
  ** (IntArray.undef_seg p (1 + (Zlength factors_2)) original))))))"

abbreviation divide_partial_solve_wit_1 :: "bool" where
  "divide_partial_solve_wit_1 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (n = 1) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((n % i) = 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(n = 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors) = cnt)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors n i)\<rceil>\<^sub>p
  &&  ((p + ((cnt + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_missing_i p (cnt + 1) (1 + cnt) original)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)))))"

abbreviation divide_partial_solve_wit_2 :: "bool" where
  "divide_partial_solve_wit_2 \<equiv>
    (\<forall> (original::int) (p::int) (factors::(int list)) (n::int) (i::int) (cnt::int).
      (((cnt + 1) < original) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      ((n % i) = 0) \<longrightarrow>
      (1 <= original) \<longrightarrow>
      (original <= INT_MAX) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= original) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= original) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt < original) \<longrightarrow>
      ((Zlength factors) = cnt) \<longrightarrow>
      (FactorizationProgress original factors n i) \<longrightarrow>
      ((  (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)
  ** (IntArray.undef_seg p (1 + cnt) original)) |-- (  \<lceil>((cnt + 1) < original)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((n % i) = 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= original)\<rceil>\<^sub>p &&
  \<lceil>(original <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= original)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= original)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt < original)\<rceil>\<^sub>p &&
  \<lceil>((Zlength factors) = cnt)\<rceil>\<^sub>p &&
  \<lceil>(FactorizationProgress original factors n i)\<rceil>\<^sub>p
  &&  ((p + ((cnt + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_missing_i p (cnt + 1) (1 + cnt) original)
  ** (IntArray.undef_seg p (0::int) (1::int))
  ** (IntArray.seg p (1::int) (1 + cnt) factors)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.undef_missing_i", "PrimeFactorization", "INT_MIN", "IntArray.seg", "IntArray.undef_seg", "FactorizationProgress", "Zlength", "IntArray.undef_full", "INT_MAX"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + integer_divide_goal_Operations 
+
  assumes proof_of_divide_safety_wit_1: "divide_safety_wit_1"
  and proof_of_divide_safety_wit_2: "divide_safety_wit_2"
  and proof_of_divide_safety_wit_3: "divide_safety_wit_3"
  and proof_of_divide_safety_wit_4: "divide_safety_wit_4"
  and proof_of_divide_safety_wit_5: "divide_safety_wit_5"
  and proof_of_divide_safety_wit_6: "divide_safety_wit_6"
  and proof_of_divide_safety_wit_7: "divide_safety_wit_7"
  and proof_of_divide_safety_wit_8: "divide_safety_wit_8"
  and proof_of_divide_safety_wit_9: "divide_safety_wit_9"
  and proof_of_divide_safety_wit_10: "divide_safety_wit_10"
  and proof_of_divide_safety_wit_11: "divide_safety_wit_11"
  and proof_of_divide_safety_wit_12: "divide_safety_wit_12"
  and proof_of_divide_safety_wit_13: "divide_safety_wit_13"
  and proof_of_divide_safety_wit_14: "divide_safety_wit_14"
  and proof_of_divide_safety_wit_15: "divide_safety_wit_15"
  and proof_of_divide_safety_wit_16: "divide_safety_wit_16"
  and proof_of_divide_safety_wit_17: "divide_safety_wit_17"
  and proof_of_divide_safety_wit_18: "divide_safety_wit_18"
  and proof_of_divide_entail_wit_1: "divide_entail_wit_1"
  and proof_of_divide_entail_wit_2: "divide_entail_wit_2"
  and proof_of_divide_entail_wit_3_1: "divide_entail_wit_3_1"
  and proof_of_divide_entail_wit_3_2: "divide_entail_wit_3_2"
  and proof_of_divide_entail_wit_4_1: "divide_entail_wit_4_1"
  and proof_of_divide_entail_wit_4_2: "divide_entail_wit_4_2"
  and proof_of_divide_entail_wit_5: "divide_entail_wit_5"
  and proof_of_divide_entail_wit_6: "divide_entail_wit_6"
  and proof_of_divide_return_wit_1: "divide_return_wit_1"
  and proof_of_divide_return_wit_2: "divide_return_wit_2"
  and proof_of_divide_partial_solve_wit_1: "divide_partial_solve_wit_1"
  and proof_of_divide_partial_solve_wit_2: "divide_partial_solve_wit_2"

end
