theory P029_817A_treasure_hunt_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P029_817A_treasure_hunt_lib"
begin

named_theorems P029_817A_treasure_hunt_goal_vc_proofs "Primary VC proofs"

locale P029_817A_treasure_hunt_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 >= x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''dy''))
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''dx''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>((x1 - x2) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (x1 - x2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 < x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''dy''))
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''dx''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>((x2 - x1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (x2 - x1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 >= y2) \<longrightarrow>
      ((AbsDiff x1 x2 :: int) = (AbsDiff x1 x2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''dy''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>((y1 - y2) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (y1 - y2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 < y2) \<longrightarrow>
      ((AbsDiff x1 x2 :: int) = (AbsDiff x1 x2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''dy''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>((y2 - y1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (y2 - y1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(((AbsDiff x1 x2 :: int) ~= (-9223372036854775808)) | (x ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(((AbsDiff y1 y2 :: int) ~= (-9223372036854775808)) | (y ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(y ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff x1 x2 :: int) % x) ~= 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) ~= 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>((((AbsDiff y1 y2 :: int) \<div> y) ~= (-9223372036854775808)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(((AbsDiff y1 y2 :: int) ~= (-9223372036854775808)) | (y ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(y ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>((((AbsDiff x1 x2 :: int) \<div> x) ~= (-9223372036854775808)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(((AbsDiff x1 x2 :: int) ~= (-9223372036854775808)) | (x ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(x ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y2'') y2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y1'') y1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x2'') x2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x1'') x1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''y'') y)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1_1 :: "bool" where
  "solver_entail_wit_1_1 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 >= x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (x1 - x2))) |-- (  \<lceil>((AbsDiff x1 x2 :: int) = (AbsDiff x1 x2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x1)\<rceil>\<^sub>p &&
  \<lceil>(x1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y1)\<rceil>\<^sub>p &&
  \<lceil>(y1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x2)\<rceil>\<^sub>p &&
  \<lceil>(x2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y2)\<rceil>\<^sub>p &&
  \<lceil>(y2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p
  &&  (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 >= x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x1 - x2) = (AbsDiff x1 x2 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_1_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 >= x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((x1 - x2) = (AbsDiff x1 x2 :: int))))"

abbreviation solver_entail_wit_1_2 :: "bool" where
  "solver_entail_wit_1_2 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 < x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (x2 - x1))) |-- (  \<lceil>((AbsDiff x1 x2 :: int) = (AbsDiff x1 x2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x1)\<rceil>\<^sub>p &&
  \<lceil>(x1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y1)\<rceil>\<^sub>p &&
  \<lceil>(y1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x2)\<rceil>\<^sub>p &&
  \<lceil>(x2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y2)\<rceil>\<^sub>p &&
  \<lceil>(y2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p
  &&  (store_int64 (cenv_variable_address qcp_selected_env ''dx'') (AbsDiff x1 x2 :: int))))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 < x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x2 - x1) = (AbsDiff x1 x2 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_2_split_goal_1 :: "bool" where
  "solver_entail_wit_1_2_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((x1 < x2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((x2 - x1) = (AbsDiff x1 x2 :: int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 >= y2) \<longrightarrow>
      ((AbsDiff x1 x2 :: int) = (AbsDiff x1 x2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (y1 - y2))) |-- (  \<lceil>((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x1)\<rceil>\<^sub>p &&
  \<lceil>(x1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y1)\<rceil>\<^sub>p &&
  \<lceil>(y1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x2)\<rceil>\<^sub>p &&
  \<lceil>(x2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y2)\<rceil>\<^sub>p &&
  \<lceil>(y2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p
  &&  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 >= y2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((y1 - y2) = (AbsDiff y1 y2 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 >= y2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((y1 - y2) = (AbsDiff y1 y2 :: int))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 < y2) \<longrightarrow>
      ((AbsDiff x1 x2 :: int) = (AbsDiff x1 x2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (y2 - y1))) |-- (  \<lceil>((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x1)\<rceil>\<^sub>p &&
  \<lceil>(x1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y1)\<rceil>\<^sub>p &&
  \<lceil>(y1 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= x2)\<rceil>\<^sub>p &&
  \<lceil>(x2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((-100000) <= y2)\<rceil>\<^sub>p &&
  \<lceil>(y2 <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p
  &&  (store_int64 (cenv_variable_address qcp_selected_env ''dy'') (AbsDiff y1 y2 :: int))))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 < y2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((y2 - y1) = (AbsDiff y1 y2 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((y1 < y2) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((y2 - y1) = (AbsDiff y1 y2 :: int))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((((AbsDiff x1 x2 :: int) \<div> x) % 2) ~= (((AbsDiff y1 y2 :: int) \<div> y) % 2)) \<longrightarrow>
      (((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (0::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((((AbsDiff x1 x2 :: int) \<div> x) % 2) ~= (((AbsDiff y1 y2 :: int) \<div> y) % 2)) \<longrightarrow>
      (((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((((AbsDiff x1 x2 :: int) \<div> x) % 2) ~= (((AbsDiff y1 y2 :: int) \<div> y) % 2)) \<longrightarrow>
      (((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (Spec x1 y1 x2 y2 x y (0::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((((AbsDiff x1 x2 :: int) \<div> x) % 2) = (((AbsDiff y1 y2 :: int) \<div> y) % 2)) \<longrightarrow>
      (((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (1::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((((AbsDiff x1 x2 :: int) \<div> x) % 2) = (((AbsDiff y1 y2 :: int) \<div> y) % 2)) \<longrightarrow>
      (((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      (((((AbsDiff x1 x2 :: int) \<div> x) % 2) = (((AbsDiff y1 y2 :: int) \<div> y) % 2)) \<longrightarrow>
      (((AbsDiff y1 y2 :: int) % y) = 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (Spec x1 y1 x2 y2 x y (1::int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff x1 x2 :: int) % x) ~= 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (0::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff x1 x2 :: int) % x) ~= 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff x1 x2 :: int) % x) ~= 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (Spec x1 y1 x2 y2 x y (0::int))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) ~= 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((AbsDiff y1 y2 :: int) = (AbsDiff y1 y2 :: int)) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (0::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) ~= 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x1 y1 x2 y2 x y (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4_split_goal_1 :: "bool" where
  "solver_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (x1::int) (y1::int) (x2::int) (y2::int) (x::int) (y::int).
      ((((AbsDiff y1 y2 :: int) % y) ~= 0) \<longrightarrow>
      (((AbsDiff x1 x2 :: int) % x) = 0) \<longrightarrow>
      ((-100000) <= x1) \<longrightarrow>
      (x1 <= 100000) \<longrightarrow>
      ((-100000) <= y1) \<longrightarrow>
      (y1 <= 100000) \<longrightarrow>
      ((-100000) <= x2) \<longrightarrow>
      (x2 <= 100000) \<longrightarrow>
      ((-100000) <= y2) \<longrightarrow>
      (y2 <= 100000) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (Spec x1 y1 x2 y2 x y (0::int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "AbsDiff"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P029_817A_treasure_hunt_goal_Operations 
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
  and proof_of_solver_entail_wit_1_1: "solver_entail_wit_1_1"
  and proof_of_solver_entail_wit_1_2: "solver_entail_wit_1_2"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"

end
