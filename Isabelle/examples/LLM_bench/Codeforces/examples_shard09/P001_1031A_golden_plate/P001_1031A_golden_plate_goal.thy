theory P001_1031A_golden_plate_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P001_1031A_golden_plate_lib"
begin

named_theorems P001_1031A_golden_plate_goal_vc_proofs "Primary VC proofs"

locale P001_1031A_golden_plate_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (w::int) (h::int) (k::int).
      ((3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''total''))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (w::int) (h::int) (k::int).
      ((3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') 0)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''H''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((h - (4 * i)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (h - (4 * i)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''H''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((4 * i) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (4 * i))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''H''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((4::int) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>(((-9223372036854775808::int)) <= 4)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''W''))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((w - (4 * i)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (w - (4 * i)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''W''))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((4 * i) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (4 * i))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''W''))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((4::int) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>(((-9223372036854775808::int)) <= 4)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''H'') (h - (4 * i)))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''H'') (h - (4 * i)))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>(((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''H'') (h - (4 * i)))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>((2 * ((w - (4 * i)) + (h - (4 * i)))) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (2 * ((w - (4 * i)) + (h - (4 * i)))))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''H'') (h - (4 * i)))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>(((w - (4 * i)) + (h - (4 * i))) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((w - (4 * i)) + (h - (4 * i))))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''H'') (h - (4 * i)))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''H'') (h - (4 * i)))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''W'') (w - (4 * i)))
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') total)) |-- (  \<lceil>(4 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 4)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') (total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''w'') # INT |-> w)
  ** ((cenv_variable_address qcp_selected_env ''h'') # INT |-> h)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''total'') (total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (w::int) (h::int) (k::int).
      ((3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(3 <= w)\<rceil>\<^sub>p &&
  \<lceil>(w <= 100)\<rceil>\<^sub>p &&
  \<lceil>(3 <= h)\<rceil>\<^sub>p &&
  \<lceil>(h <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= 25)\<rceil>\<^sub>p &&
  \<lceil>(((*) (4::int) k :: int) <= ((min w h :: int) + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(0 = (((2 * 0) * ((w + h) - 2)) - ((8 * 0) * (0 - 1))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 10000)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (w::int) (h::int) (k::int).
      ((3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(k <= 25)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (w::int) (h::int) (k::int).
      ((3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (k <= 25)))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(3 <= w)\<rceil>\<^sub>p &&
  \<lceil>(w <= 100)\<rceil>\<^sub>p &&
  \<lceil>(3 <= h)\<rceil>\<^sub>p &&
  \<lceil>(h <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= 25)\<rceil>\<^sub>p &&
  \<lceil>(((*) (4::int) k :: int) <= ((min w h :: int) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= k)\<rceil>\<^sub>p &&
  \<lceil>((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) = (((2 * (i + 1)) * ((w + h) - 2)) - ((8 * (i + 1)) * ((i + 1) - 1))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)))\<rceil>\<^sub>p &&
  \<lceil>((total + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 10000)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)))\<rceil>\<^sub>p &&
  \<lceil>(((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) = (((2 * (i + 1)) * ((w + h) - 2)) - ((8 * (i + 1)) * ((i + 1) - 1))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      (((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) <= 10000)))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      (0 <= ((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)))))"

abbreviation solver_entail_wit_2_split_goal_3 :: "bool" where
  "solver_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i < k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      (((((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))) + ((2 * ((w - (4 * i)) + (h - (4 * i)))) - 4)) = (((2 * (i + 1)) * ((w + h) - 2)) - ((8 * (i + 1)) * ((i + 1) - 1))))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i >= k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec w h k total)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i >= k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec w h k (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (w::int) (h::int) (k::int) (i::int) (total::int).
      ((i >= k) \<longrightarrow>
      (3 <= w) \<longrightarrow>
      (w <= 100) \<longrightarrow>
      (3 <= h) \<longrightarrow>
      (h <= 100) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= 25) \<longrightarrow>
      (((*) (4::int) k :: int) <= ((min w h :: int) + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (total = (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1)))) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= 10000) \<longrightarrow>
      (Spec w h k (((2 * i) * ((w + h) - 2)) - ((8 * i) * (i - 1))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "min", "(*)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P001_1031A_golden_plate_goal_Operations 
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
  and proof_of_solver_safety_wit_12: "solver_safety_wit_12"
  and proof_of_solver_safety_wit_13: "solver_safety_wit_13"
  and proof_of_solver_safety_wit_14: "solver_safety_wit_14"
  and proof_of_solver_safety_wit_15: "solver_safety_wit_15"
  and proof_of_solver_safety_wit_16: "solver_safety_wit_16"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"

end
