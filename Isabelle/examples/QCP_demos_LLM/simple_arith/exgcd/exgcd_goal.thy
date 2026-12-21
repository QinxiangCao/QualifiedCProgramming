theory exgcd_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems exgcd_goal_vc_proofs "Primary VC proofs"

locale exgcd_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation exgcd_safety_wit_1 :: "bool" where
  "exgcd_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_2 :: "bool" where
  "exgcd_safety_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_3 :: "bool" where
  "exgcd_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>((1::int) ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_4 :: "bool" where
  "exgcd_safety_wit_4 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_5 :: "bool" where
  "exgcd_safety_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_6 :: "bool" where
  "exgcd_safety_wit_6 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_7 :: "bool" where
  "exgcd_safety_wit_7 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_8 :: "bool" where
  "exgcd_safety_wit_8 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |-> (-1))
  ** (y # INT |->_)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_9 :: "bool" where
  "exgcd_safety_wit_9 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |-> 0)
  ** (y # INT |->_)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_10 :: "bool" where
  "exgcd_safety_wit_10 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |-> 1)
  ** (y # INT |->_)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_11 :: "bool" where
  "exgcd_safety_wit_11 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>((a ~= (INT_MIN)) | (b ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_12 :: "bool" where
  "exgcd_safety_wit_12 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((x_v - ((a \<div> b) * y_v)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_v - ((a \<div> b) * y_v)))\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_13 :: "bool" where
  "exgcd_safety_wit_13 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>(((a \<div> b) * y_v) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((a \<div> b) * y_v))\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_14 :: "bool" where
  "exgcd_safety_wit_14 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((a ~= (INT_MIN)) | (b ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_15 :: "bool" where
  "exgcd_safety_wit_15 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((x_v - ((a \<div> b) * y_v)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_v - ((a \<div> b) * y_v)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((x_v - ((a \<div> b) * y_v)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_v - ((a \<div> b) * y_v)))\<rceil>\<^sub>p)))))"

abbreviation exgcd_safety_wit_15_split_goal_1 :: "bool" where
  "exgcd_safety_wit_15_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((x_v - ((a \<div> b) * y_v)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_15_split_goal_2 :: "bool" where
  "exgcd_safety_wit_15_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((INT_MIN) <= (x_v - ((a \<div> b) * y_v)))\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_16 :: "bool" where
  "exgcd_safety_wit_16 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>(((a \<div> b) * y_v) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((a \<div> b) * y_v))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>(((a \<div> b) * y_v) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((a \<div> b) * y_v))\<rceil>\<^sub>p)))))"

abbreviation exgcd_safety_wit_16_split_goal_1 :: "bool" where
  "exgcd_safety_wit_16_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>(((a \<div> b) * y_v) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_16_split_goal_2 :: "bool" where
  "exgcd_safety_wit_16_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((INT_MIN) <= ((a \<div> b) * y_v))\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_17 :: "bool" where
  "exgcd_safety_wit_17 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((a ~= (INT_MIN)) | (b ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_18 :: "bool" where
  "exgcd_safety_wit_18 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((x_v - ((a \<div> b) * y_v)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_v - ((a \<div> b) * y_v)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((x_v - ((a \<div> b) * y_v)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x_v - ((a \<div> b) * y_v)))\<rceil>\<^sub>p)))))"

abbreviation exgcd_safety_wit_18_split_goal_1 :: "bool" where
  "exgcd_safety_wit_18_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((x_v - ((a \<div> b) * y_v)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_18_split_goal_2 :: "bool" where
  "exgcd_safety_wit_18_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((INT_MIN) <= (x_v - ((a \<div> b) * y_v)))\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_19 :: "bool" where
  "exgcd_safety_wit_19 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>(((a \<div> b) * y_v) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((a \<div> b) * y_v))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>(((a \<div> b) * y_v) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((a \<div> b) * y_v))\<rceil>\<^sub>p)))))"

abbreviation exgcd_safety_wit_19_split_goal_1 :: "bool" where
  "exgcd_safety_wit_19_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>(((a \<div> b) * y_v) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_19_split_goal_2 :: "bool" where
  "exgcd_safety_wit_19_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((INT_MIN) <= ((a \<div> b) * y_v))\<rceil>\<^sub>p))))"

abbreviation exgcd_safety_wit_20 :: "bool" where
  "exgcd_safety_wit_20 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> x_v)
  ** (x # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)) |-- (  \<lceil>((a ~= (INT_MIN)) | (b ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p))))"

abbreviation exgcd_return_wit_1 :: "bool" where
  "exgcd_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> (x_v - ((a \<div> b) * y_v)))
  ** (x # INT |-> y_v)) |-- (  EX x_v_2::int. EX y_v_2::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v_2) + (b * y_v_2)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((a % b) = 0)\<rceil>\<^sub>p &&
  \<lceil>(x_v_2 = 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs y_v_2) <= 1)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v_2)
  ** (y # INT |-> y_v_2)))))) \<or>
(
(\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zabs (x_v - ((a \<div> b) * 0))) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((a * 0) + (b * (x_v - ((a \<div> b) * 0)))) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation exgcd_return_wit_1_split_goal_1 :: "bool" where
  "exgcd_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs (x_v - ((a \<div> b) * 0))) <= 1)))"

abbreviation exgcd_return_wit_1_split_goal_2 :: "bool" where
  "exgcd_return_wit_1_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (((a * 0) + (b * (x_v - ((a \<div> b) * 0)))) = (Zgcd a b))))"

abbreviation exgcd_return_wit_1_split_goal_3 :: "bool" where
  "exgcd_return_wit_1_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) = 0) \<longrightarrow>
      ((Zabs x_v) <= 1) \<longrightarrow>
      (y_v = 0) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (retval = (Zgcd a b))))"

abbreviation exgcd_return_wit_2 :: "bool" where
  "exgcd_return_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> (x_v - ((a \<div> b) * y_v)))
  ** (x # INT |-> y_v)) |-- (  EX x_v_2::int. EX y_v_2::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v_2) + (b * y_v_2)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((a % b) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs x_v_2) <= ((Zabs b) \<div> (Zgcd a b)))\<rceil>\<^sub>p &&
  \<lceil>((Zabs y_v_2) <= ((Zabs a) \<div> (Zgcd a b)))\<rceil>\<^sub>p
  &&  (x # INT |-> x_v_2)
  ** (y # INT |-> y_v_2)))))) \<or>
(
(\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zabs (0 - ((a \<div> b) * y_v))) <= ((Zabs a) \<div> (Zgcd a b)))\<rceil>\<^sub>p &&
  \<lceil>((Zabs y_v) <= ((Zabs b) \<div> (Zgcd a b)))\<rceil>\<^sub>p &&
  \<lceil>(((a * y_v) + (b * (0 - ((a \<div> b) * y_v)))) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation exgcd_return_wit_2_split_goal_1 :: "bool" where
  "exgcd_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs (0 - ((a \<div> b) * y_v))) <= ((Zabs a) \<div> (Zgcd a b)))))"

abbreviation exgcd_return_wit_2_split_goal_2 :: "bool" where
  "exgcd_return_wit_2_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd a b)))))"

abbreviation exgcd_return_wit_2_split_goal_3 :: "bool" where
  "exgcd_return_wit_2_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (((a * y_v) + (b * (0 - ((a \<div> b) * y_v)))) = (Zgcd a b))))"

abbreviation exgcd_return_wit_2_split_goal_4 :: "bool" where
  "exgcd_return_wit_2_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) = 0) \<longrightarrow>
      (x_v = 0) \<longrightarrow>
      ((Zabs y_v) <= 1) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (retval = (Zgcd a b))))"

abbreviation exgcd_return_wit_3 :: "bool" where
  "exgcd_return_wit_3 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (y # INT |-> (x_v - ((a \<div> b) * y_v)))
  ** (x # INT |-> y_v)) |-- (  EX x_v_2::int. EX y_v_2::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v_2) + (b * y_v_2)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((a % b) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs x_v_2) <= ((Zabs b) \<div> (Zgcd a b)))\<rceil>\<^sub>p &&
  \<lceil>((Zabs y_v_2) <= ((Zabs a) \<div> (Zgcd a b)))\<rceil>\<^sub>p
  &&  (x # INT |-> x_v_2)
  ** (y # INT |-> y_v_2)))))) \<or>
(
(\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zabs (x_v - ((a \<div> b) * y_v))) <= ((Zabs a) \<div> (Zgcd a b)))\<rceil>\<^sub>p &&
  \<lceil>((Zabs y_v) <= ((Zabs b) \<div> (Zgcd a b)))\<rceil>\<^sub>p &&
  \<lceil>(((a * y_v) + (b * (x_v - ((a \<div> b) * y_v)))) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation exgcd_return_wit_3_split_goal_1 :: "bool" where
  "exgcd_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs (x_v - ((a \<div> b) * y_v))) <= ((Zabs a) \<div> (Zgcd a b)))))"

abbreviation exgcd_return_wit_3_split_goal_2 :: "bool" where
  "exgcd_return_wit_3_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd a b)))))"

abbreviation exgcd_return_wit_3_split_goal_3 :: "bool" where
  "exgcd_return_wit_3_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (((a * y_v) + (b * (x_v - ((a \<div> b) * y_v)))) = (Zgcd a b))))"

abbreviation exgcd_return_wit_3_split_goal_4 :: "bool" where
  "exgcd_return_wit_3_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd b (a % b))) \<longrightarrow>
      (((b * x_v) + ((a % b) * y_v)) = (Zgcd b (a % b))) \<longrightarrow>
      ((a % b) ~= 0) \<longrightarrow>
      ((b % (a % b)) ~= 0) \<longrightarrow>
      ((Zabs x_v) <= ((Zabs (a % b)) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      ((Zabs y_v) <= ((Zabs b) \<div> (Zgcd b (a % b)))) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (retval = (Zgcd a b))))"

abbreviation exgcd_return_wit_4 :: "bool" where
  "exgcd_return_wit_4 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (x # INT |-> (-1))
  ** (y # INT |-> 0)) |-- (  EX x_v::int. EX y_v::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v) + (b * y_v)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b = 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs x_v) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(y_v = 0)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v)
  ** (y # INT |-> y_v)))))) \<or>
(
(\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zabs (-(1::int))) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((a * (-1)) + (0 * 0)) = (Zgcd a (0::int)))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zgcd a (0::int)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation exgcd_return_wit_4_split_goal_1 :: "bool" where
  "exgcd_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs (-(1::int))) <= 1)))"

abbreviation exgcd_return_wit_4_split_goal_2 :: "bool" where
  "exgcd_return_wit_4_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (((a * (-1)) + (0 * 0)) = (Zgcd a (0::int)))))"

abbreviation exgcd_return_wit_4_split_goal_3 :: "bool" where
  "exgcd_return_wit_4_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (retval = (Zgcd a (0::int)))))"

abbreviation exgcd_return_wit_5 :: "bool" where
  "exgcd_return_wit_5 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (x # INT |-> 0)
  ** (y # INT |-> 0)) |-- (  EX x_v::int. EX y_v::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v) + (b * y_v)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b = 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs x_v) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(y_v = 0)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v)
  ** (y # INT |-> y_v)))))) \<or>
(
(\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zabs (0::int)) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((0 * 0) + (0 * 0)) = (Zgcd (0::int) (0::int)))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zgcd (0::int) (0::int)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation exgcd_return_wit_5_split_goal_1 :: "bool" where
  "exgcd_return_wit_5_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs (0::int)) <= 1)))"

abbreviation exgcd_return_wit_5_split_goal_2 :: "bool" where
  "exgcd_return_wit_5_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (((0 * 0) + (0 * 0)) = (Zgcd (0::int) (0::int)))))"

abbreviation exgcd_return_wit_5_split_goal_3 :: "bool" where
  "exgcd_return_wit_5_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (retval = (Zgcd (0::int) (0::int)))))"

abbreviation exgcd_return_wit_6 :: "bool" where
  "exgcd_return_wit_6 \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (x # INT |-> 1)
  ** (y # INT |-> 0)) |-- (  EX x_v::int. EX y_v::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v) + (b * y_v)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b = 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs x_v) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(y_v = 0)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v)
  ** (y # INT |-> y_v)))))) \<or>
(
(\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zabs (1::int)) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(((a * 1) + (0 * 0)) = (Zgcd a (0::int)))\<rceil>\<^sub>p &&
  \<lceil>(retval = (Zgcd a (0::int)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation exgcd_return_wit_6_split_goal_1 :: "bool" where
  "exgcd_return_wit_6_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((Zabs (1::int)) <= 1)))"

abbreviation exgcd_return_wit_6_split_goal_2 :: "bool" where
  "exgcd_return_wit_6_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (((a * 1) + (0 * 0)) = (Zgcd a (0::int)))))"

abbreviation exgcd_return_wit_6_split_goal_3 :: "bool" where
  "exgcd_return_wit_6_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (retval::int).
      ((retval = (Zabs a)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (retval = (Zgcd a (0::int)))))"

abbreviation exgcd_partial_solve_wit_1 :: "bool" where
  "exgcd_partial_solve_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a < 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (x # INT |-> (-1))
  ** (y # INT |-> 0)) |-- (  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(a < 0)\<rceil>\<^sub>p &&
  \<lceil>(b = 0)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p
  &&  (x # INT |-> (-1))
  ** (y # INT |-> 0)))))"

abbreviation exgcd_partial_solve_wit_2 :: "bool" where
  "exgcd_partial_solve_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a = 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (x # INT |-> 0)
  ** (y # INT |-> 0)) |-- (  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(a = 0)\<rceil>\<^sub>p &&
  \<lceil>(a >= 0)\<rceil>\<^sub>p &&
  \<lceil>(b = 0)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p
  &&  (x # INT |-> 0)
  ** (y # INT |-> 0)))))"

abbreviation exgcd_partial_solve_wit_3 :: "bool" where
  "exgcd_partial_solve_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((a ~= 0) \<longrightarrow>
      (a >= 0) \<longrightarrow>
      (b = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (x # INT |-> 1)
  ** (y # INT |-> 0)) |-- (  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(a >= 0)\<rceil>\<^sub>p &&
  \<lceil>(b = 0)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p
  &&  (x # INT |-> 1)
  ** (y # INT |-> 0)))))"

abbreviation exgcd_partial_solve_wit_4_pure :: "bool" where
  "exgcd_partial_solve_wit_4_pure \<equiv>
    (
(\<forall> (a::int) (b::int) (x::int) (y::int).
      ((b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>((a % b) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < (a % b))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (a::int) (b::int) (x::int) (y::int).
      ((b >= INT_MIN) \<longrightarrow>
      (a >= INT_MIN) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(INT_MIN < (a % b))\<rceil>\<^sub>p &&
  \<lceil>((a % b) <= INT_MAX)\<rceil>\<^sub>p)))))"

abbreviation exgcd_partial_solve_wit_4_pure_split_goal_1 :: "bool" where
  "exgcd_partial_solve_wit_4_pure_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((b >= INT_MIN) \<longrightarrow>
      (a >= INT_MIN) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(INT_MIN < (a % b))\<rceil>\<^sub>p))))"

abbreviation exgcd_partial_solve_wit_4_pure_split_goal_2 :: "bool" where
  "exgcd_partial_solve_wit_4_pure_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((b >= INT_MIN) \<longrightarrow>
      (a >= INT_MIN) \<longrightarrow>
      (b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>((a % b) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation exgcd_partial_solve_wit_4_aux :: "bool" where
  "exgcd_partial_solve_wit_4_aux \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      ((b ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      ((  (x # INT |->_)
  ** (y # INT |->_)) |-- (  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < (a % b))\<rceil>\<^sub>p &&
  \<lceil>((a % b) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p
  &&  (y # INT |->_)
  ** (x # INT |->_)))))"

abbreviation exgcd_partial_solve_wit_4 :: "bool" where
  "exgcd_partial_solve_wit_4 \<equiv>
    (exgcd_partial_solve_wit_4_pure) \<longrightarrow> (exgcd_partial_solve_wit_4_aux)"

abbreviation exgcd_Proof_entail_Inter :: "bool" where
  "exgcd_Proof_entail_Inter \<equiv>
    (\<forall> (a::int) (b::int) (x::int) (y::int).
      (  (\<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p
  &&  (x # INT |->_)
  ** (y # INT |->_)) |-- (  (\<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p
  &&  (x # INT |->_)
  ** (y # INT |->_)) ** (ALL retval::int.   ((EX x_v_2::int. EX y_v_2::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v_2) + (b * y_v_2)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b = 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs x_v_2) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(y_v_2 = 0)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v_2)
  ** (y # INT |-> y_v_2))
  ||
  (EX x_v_3::int. EX y_v_3::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v_3) + (b * y_v_3)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((a % b) = 0)\<rceil>\<^sub>p &&
  \<lceil>(x_v_3 = 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs y_v_3) <= 1)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v_3)
  ** (y # INT |-> y_v_3))
  ||
  (EX x_v_4::int. EX y_v_4::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v_4) + (b * y_v_4)) = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(b ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((a % b) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((Zabs x_v_4) <= ((Zabs b) \<div> (Zgcd a b)))\<rceil>\<^sub>p &&
  \<lceil>((Zabs y_v_4) <= ((Zabs a) \<div> (Zgcd a b)))\<rceil>\<^sub>p
  &&  (x # INT |-> x_v_4)
  ** (y # INT |-> y_v_4))) -*   (EX x_v::int. EX y_v::int.
  \<lceil>(retval = (Zgcd a b))\<rceil>\<^sub>p &&
  \<lceil>(((a * x_v) + (b * y_v)) = (Zgcd a b))\<rceil>\<^sub>p
  &&  (x # INT |-> x_v)
  ** (y # INT |-> y_v))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Zabs", "Zgcd", "INT_MAX", "INT_MIN"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + exgcd_goal_Operations 
+
  assumes proof_of_exgcd_safety_wit_1: "exgcd_safety_wit_1"
  and proof_of_exgcd_safety_wit_2: "exgcd_safety_wit_2"
  and proof_of_exgcd_safety_wit_3: "exgcd_safety_wit_3"
  and proof_of_exgcd_safety_wit_4: "exgcd_safety_wit_4"
  and proof_of_exgcd_safety_wit_5: "exgcd_safety_wit_5"
  and proof_of_exgcd_safety_wit_6: "exgcd_safety_wit_6"
  and proof_of_exgcd_safety_wit_7: "exgcd_safety_wit_7"
  and proof_of_exgcd_safety_wit_8: "exgcd_safety_wit_8"
  and proof_of_exgcd_safety_wit_9: "exgcd_safety_wit_9"
  and proof_of_exgcd_safety_wit_10: "exgcd_safety_wit_10"
  and proof_of_exgcd_safety_wit_11: "exgcd_safety_wit_11"
  and proof_of_exgcd_safety_wit_12: "exgcd_safety_wit_12"
  and proof_of_exgcd_safety_wit_13: "exgcd_safety_wit_13"
  and proof_of_exgcd_safety_wit_14: "exgcd_safety_wit_14"
  and proof_of_exgcd_safety_wit_15: "exgcd_safety_wit_15"
  and proof_of_exgcd_safety_wit_16: "exgcd_safety_wit_16"
  and proof_of_exgcd_safety_wit_17: "exgcd_safety_wit_17"
  and proof_of_exgcd_safety_wit_18: "exgcd_safety_wit_18"
  and proof_of_exgcd_safety_wit_19: "exgcd_safety_wit_19"
  and proof_of_exgcd_safety_wit_20: "exgcd_safety_wit_20"
  and proof_of_exgcd_return_wit_1: "exgcd_return_wit_1"
  and proof_of_exgcd_return_wit_2: "exgcd_return_wit_2"
  and proof_of_exgcd_return_wit_3: "exgcd_return_wit_3"
  and proof_of_exgcd_return_wit_4: "exgcd_return_wit_4"
  and proof_of_exgcd_return_wit_5: "exgcd_return_wit_5"
  and proof_of_exgcd_return_wit_6: "exgcd_return_wit_6"
  and proof_of_exgcd_partial_solve_wit_1: "exgcd_partial_solve_wit_1"
  and proof_of_exgcd_partial_solve_wit_2: "exgcd_partial_solve_wit_2"
  and proof_of_exgcd_partial_solve_wit_3: "exgcd_partial_solve_wit_3"
  and proof_of_exgcd_partial_solve_wit_4_pure: "exgcd_partial_solve_wit_4_pure"
  and proof_of_exgcd_partial_solve_wit_4: "exgcd_partial_solve_wit_4"
  and proof_of_exgcd_Proof_entail_Inter: "exgcd_Proof_entail_Inter"

end
