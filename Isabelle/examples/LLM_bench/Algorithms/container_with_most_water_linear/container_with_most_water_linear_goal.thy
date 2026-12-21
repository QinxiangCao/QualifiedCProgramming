theory container_with_most_water_linear_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "container_with_most_water_linear_lib"
begin

named_theorems container_with_most_water_linear_goal_vc_proofs "Primary VC proofs"

locale container_with_most_water_linear_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation maxAreaLinear_safety_wit_1 :: "bool" where
  "maxAreaLinear_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_2 :: "bool" where
  "maxAreaLinear_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((height = 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_3 :: "bool" where
  "maxAreaLinear_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_4 :: "bool" where
  "maxAreaLinear_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize < 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_5 :: "bool" where
  "maxAreaLinear_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize >= 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_6 :: "bool" where
  "maxAreaLinear_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize >= 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>((heightSize - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (heightSize - 1))\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_7 :: "bool" where
  "maxAreaLinear_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize >= 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_8 :: "bool" where
  "maxAreaLinear_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize >= 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> (heightSize - 1))
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_9 :: "bool" where
  "maxAreaLinear_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''width'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)
  ** (IntArray.full height heightSize l)) |-- (  \<lceil>((right - left) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (right - left))\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_10 :: "bool" where
  "maxAreaLinear_safety_wit_10 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth left l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(((right - left) * (Znth left l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth left l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(((right - left) * (Znth left l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p)))))"

abbreviation maxAreaLinear_safety_wit_10_split_goal_1 :: "bool" where
  "maxAreaLinear_safety_wit_10_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth left l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(((right - left) * (Znth left l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_10_split_goal_2 :: "bool" where
  "maxAreaLinear_safety_wit_10_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth left l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>((INT_MIN) <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_11 :: "bool" where
  "maxAreaLinear_safety_wit_11 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth right l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(((right - left) * (Znth right l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth right l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(((right - left) * (Znth right l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p)))))"

abbreviation maxAreaLinear_safety_wit_11_split_goal_1 :: "bool" where
  "maxAreaLinear_safety_wit_11_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth right l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(((right - left) * (Znth right l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_11_split_goal_2 :: "bool" where
  "maxAreaLinear_safety_wit_11_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> (Znth right l 0))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (right - left))
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>((INT_MIN) <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_12 :: "bool" where
  "maxAreaLinear_safety_wit_12 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> shorterHeight)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |-> area)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>((left + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left + 1))\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_13 :: "bool" where
  "maxAreaLinear_safety_wit_13 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> shorterHeight)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |-> area)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_14 :: "bool" where
  "maxAreaLinear_safety_wit_14 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> shorterHeight)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |-> area)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>((right - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (right - 1))\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_safety_wit_15 :: "bool" where
  "maxAreaLinear_safety_wit_15 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)
  ** ((cenv_variable_address qcp_selected_env ''height'') # PTR |-> height)
  ** ((cenv_variable_address qcp_selected_env ''heightSize'') # INT |-> heightSize)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''shorterHeight'') # INT |-> shorterHeight)
  ** ((cenv_variable_address qcp_selected_env ''area'') # INT |-> area)
  ** ((cenv_variable_address qcp_selected_env ''maximumArea'') # INT |-> maximumArea)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxAreaLinear_entail_wit_1 :: "bool" where
  "maxAreaLinear_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize >= 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (heightSize - 1))\<rceil>\<^sub>p &&
  \<lceil>((heightSize - 1) < heightSize)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l (0::int) (heightSize - 1) (0::int))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize >= 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LinearContainerTwoPointerInvariant l (0::int) (heightSize - 1) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_entail_wit_1_split_goal_1 :: "bool" where
  "maxAreaLinear_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int).
      ((heightSize >= 2) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      (height ~= 0) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l (0::int) (heightSize - 1) (0::int))))"

abbreviation maxAreaLinear_entail_wit_2_1 :: "bool" where
  "maxAreaLinear_entail_wit_2_1 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>((right - left) = (right - left))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (right - left))\<rceil>\<^sub>p &&
  \<lceil>((right - left) <= 99999)\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth left l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LinearContainerTwoPointerInvariant l left right ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth left l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_entail_wit_2_1_split_goal_1 :: "bool" where
  "maxAreaLinear_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right ((right - left) * (Znth left l 0)))))"

abbreviation maxAreaLinear_entail_wit_2_1_split_goal_2 :: "bool" where
  "maxAreaLinear_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (((right - left) * (Znth left l 0)) <= 999990000)))"

abbreviation maxAreaLinear_entail_wit_2_1_split_goal_3 :: "bool" where
  "maxAreaLinear_entail_wit_2_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (((right - left) * (Znth left l 0)) = (LinearContainerArea l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_2_1_split_goal_4 :: "bool" where
  "maxAreaLinear_entail_wit_2_1_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth left l 0) <= 10000)))"

abbreviation maxAreaLinear_entail_wit_2_1_split_goal_5 :: "bool" where
  "maxAreaLinear_entail_wit_2_1_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= (Znth left l 0))))"

abbreviation maxAreaLinear_entail_wit_2_1_split_goal_6 :: "bool" where
  "maxAreaLinear_entail_wit_2_1_split_goal_6 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth left l 0) = (LinearContainerHeight l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_2_2 :: "bool" where
  "maxAreaLinear_entail_wit_2_2 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>((right - left) = (right - left))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (right - left))\<rceil>\<^sub>p &&
  \<lceil>((right - left) <= 99999)\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth right l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LinearContainerTwoPointerInvariant l left right ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth right l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_entail_wit_2_2_split_goal_1 :: "bool" where
  "maxAreaLinear_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right ((right - left) * (Znth right l 0)))))"

abbreviation maxAreaLinear_entail_wit_2_2_split_goal_2 :: "bool" where
  "maxAreaLinear_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (((right - left) * (Znth right l 0)) <= 999990000)))"

abbreviation maxAreaLinear_entail_wit_2_2_split_goal_3 :: "bool" where
  "maxAreaLinear_entail_wit_2_2_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (((right - left) * (Znth right l 0)) = (LinearContainerArea l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_2_2_split_goal_4 :: "bool" where
  "maxAreaLinear_entail_wit_2_2_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth right l 0) <= 10000)))"

abbreviation maxAreaLinear_entail_wit_2_2_split_goal_5 :: "bool" where
  "maxAreaLinear_entail_wit_2_2_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= (Znth right l 0))))"

abbreviation maxAreaLinear_entail_wit_2_2_split_goal_6 :: "bool" where
  "maxAreaLinear_entail_wit_2_2_split_goal_6 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) > maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth right l 0) = (LinearContainerHeight l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_2_3 :: "bool" where
  "maxAreaLinear_entail_wit_2_3 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>((right - left) = (right - left))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (right - left))\<rceil>\<^sub>p &&
  \<lceil>((right - left) <= 99999)\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth left l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 <= ((right - left) * (Znth left l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth left l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth left l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_entail_wit_2_3_split_goal_1 :: "bool" where
  "maxAreaLinear_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= ((right - left) * (Znth left l 0)))))"

abbreviation maxAreaLinear_entail_wit_2_3_split_goal_2 :: "bool" where
  "maxAreaLinear_entail_wit_2_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (((right - left) * (Znth left l 0)) = (LinearContainerArea l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_2_3_split_goal_3 :: "bool" where
  "maxAreaLinear_entail_wit_2_3_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth left l 0) <= 10000)))"

abbreviation maxAreaLinear_entail_wit_2_3_split_goal_4 :: "bool" where
  "maxAreaLinear_entail_wit_2_3_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= (Znth left l 0))))"

abbreviation maxAreaLinear_entail_wit_2_3_split_goal_5 :: "bool" where
  "maxAreaLinear_entail_wit_2_3_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth left l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth left l 0) = (LinearContainerHeight l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_2_4 :: "bool" where
  "maxAreaLinear_entail_wit_2_4 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>((right - left) = (right - left))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (right - left))\<rceil>\<^sub>p &&
  \<lceil>((right - left) <= 99999)\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth right l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 <= ((right - left) * (Znth right l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((right - left) * (Znth right l 0)) = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth right l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth right l 0) = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_entail_wit_2_4_split_goal_1 :: "bool" where
  "maxAreaLinear_entail_wit_2_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= ((right - left) * (Znth right l 0)))))"

abbreviation maxAreaLinear_entail_wit_2_4_split_goal_2 :: "bool" where
  "maxAreaLinear_entail_wit_2_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (((right - left) * (Znth right l 0)) = (LinearContainerArea l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_2_4_split_goal_3 :: "bool" where
  "maxAreaLinear_entail_wit_2_4_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth right l 0) <= 10000)))"

abbreviation maxAreaLinear_entail_wit_2_4_split_goal_4 :: "bool" where
  "maxAreaLinear_entail_wit_2_4_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= (Znth right l 0))))"

abbreviation maxAreaLinear_entail_wit_2_4_split_goal_5 :: "bool" where
  "maxAreaLinear_entail_wit_2_4_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((((right - left) * (Znth right l 0)) <= maximumArea) \<longrightarrow>
      ((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Znth right l 0) = (LinearContainerHeight l left right :: int))))"

abbreviation maxAreaLinear_entail_wit_3_1 :: "bool" where
  "maxAreaLinear_entail_wit_3_1 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l (left + 1) right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LinearContainerTwoPointerInvariant l (left + 1) right maximumArea)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_entail_wit_3_1_split_goal_1 :: "bool" where
  "maxAreaLinear_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l (left + 1) right maximumArea)))"

abbreviation maxAreaLinear_entail_wit_3_2 :: "bool" where
  "maxAreaLinear_entail_wit_3_2 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= (right - 1))\<rceil>\<^sub>p &&
  \<lceil>((right - 1) < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left (right - 1) maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LinearContainerTwoPointerInvariant l left (right - 1) maximumArea)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_entail_wit_3_2_split_goal_1 :: "bool" where
  "maxAreaLinear_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left (right - 1) maximumArea)))"

abbreviation maxAreaLinear_return_wit_1 :: "bool" where
  "maxAreaLinear_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((left >= right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(MaximumContainerArea l maximumArea)\<rceil>\<^sub>p
  &&  (IntArray.full height heightSize l)))))) \<or>
(
(\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((left >= right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MaximumContainerArea l maximumArea)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxAreaLinear_return_wit_1_split_goal_1 :: "bool" where
  "maxAreaLinear_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((left >= right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MaximumContainerArea l maximumArea)))"

abbreviation maxAreaLinear_partial_solve_wit_1 :: "bool" where
  "maxAreaLinear_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((height + (left * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth left l 0))
  ** (IntArray.missing_i height left (0::int) heightSize l)))))"

abbreviation maxAreaLinear_partial_solve_wit_2 :: "bool" where
  "maxAreaLinear_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      ((left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((height + (right * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth right l 0))
  ** (IntArray.missing_i height right (0::int) heightSize l)))))"

abbreviation maxAreaLinear_partial_solve_wit_3 :: "bool" where
  "maxAreaLinear_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) < (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>((Znth left l 0) < (Znth right l 0))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((height + (left * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth left l 0))
  ** (IntArray.missing_i height left (0::int) heightSize l)))))"

abbreviation maxAreaLinear_partial_solve_wit_4 :: "bool" where
  "maxAreaLinear_partial_solve_wit_4 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (maximumArea::int).
      (((Znth left l 0) >= (Znth right l 0)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>((Znth left l 0) >= (Znth right l 0))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((height + (right * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth right l 0))
  ** (IntArray.missing_i height right (0::int) heightSize l)))))"

abbreviation maxAreaLinear_partial_solve_wit_5 :: "bool" where
  "maxAreaLinear_partial_solve_wit_5 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      ((2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(width = (right - left))\<rceil>\<^sub>p &&
  \<lceil>(1 <= width)\<rceil>\<^sub>p &&
  \<lceil>(width <= 99999)\<rceil>\<^sub>p &&
  \<lceil>(shorterHeight = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= shorterHeight)\<rceil>\<^sub>p &&
  \<lceil>(shorterHeight <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(area = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= area)\<rceil>\<^sub>p &&
  \<lceil>(area <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((height + (left * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth left l 0))
  ** (IntArray.missing_i height left (0::int) heightSize l)))))"

abbreviation maxAreaLinear_partial_solve_wit_6 :: "bool" where
  "maxAreaLinear_partial_solve_wit_6 \<equiv>
    (\<forall> (l::(int list)) (height::int) (heightSize::int) (left::int) (right::int) (width::int) (shorterHeight::int) (area::int) (maximumArea::int).
      ((2 <= heightSize) \<longrightarrow>
      (heightSize <= 100000) \<longrightarrow>
      ((Zlength l) = heightSize) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < heightSize) \<longrightarrow>
      (width = (right - left)) \<longrightarrow>
      (1 <= width) \<longrightarrow>
      (width <= 99999) \<longrightarrow>
      (shorterHeight = (LinearContainerHeight l left right :: int)) \<longrightarrow>
      (0 <= shorterHeight) \<longrightarrow>
      (shorterHeight <= 10000) \<longrightarrow>
      (area = (LinearContainerArea l left right :: int)) \<longrightarrow>
      (0 <= area) \<longrightarrow>
      (area <= maximumArea) \<longrightarrow>
      (0 <= maximumArea) \<longrightarrow>
      (maximumArea <= 999990000) \<longrightarrow>
      (LinearContainerTwoPointerInvariant l left right maximumArea) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full height heightSize l)) |-- (  \<lceil>(2 <= heightSize)\<rceil>\<^sub>p &&
  \<lceil>(heightSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = heightSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < heightSize)\<rceil>\<^sub>p &&
  \<lceil>(width = (right - left))\<rceil>\<^sub>p &&
  \<lceil>(1 <= width)\<rceil>\<^sub>p &&
  \<lceil>(width <= 99999)\<rceil>\<^sub>p &&
  \<lceil>(shorterHeight = (LinearContainerHeight l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= shorterHeight)\<rceil>\<^sub>p &&
  \<lceil>(shorterHeight <= 10000)\<rceil>\<^sub>p &&
  \<lceil>(area = (LinearContainerArea l left right :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= area)\<rceil>\<^sub>p &&
  \<lceil>(area <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(0 <= maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(maximumArea <= 999990000)\<rceil>\<^sub>p &&
  \<lceil>(LinearContainerTwoPointerInvariant l left right maximumArea)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((height + (right * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth right l 0))
  ** (IntArray.missing_i height right (0::int) heightSize l)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "MaximumContainerArea", "LinearContainerArea", "LinearContainerHeight", "LinearContainerTwoPointerInvariant", "IntArray.full", "(>=)", "(<=)", "List.list_all", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + container_with_most_water_linear_goal_Operations 
+
  assumes proof_of_maxAreaLinear_safety_wit_1: "maxAreaLinear_safety_wit_1"
  and proof_of_maxAreaLinear_safety_wit_2: "maxAreaLinear_safety_wit_2"
  and proof_of_maxAreaLinear_safety_wit_3: "maxAreaLinear_safety_wit_3"
  and proof_of_maxAreaLinear_safety_wit_4: "maxAreaLinear_safety_wit_4"
  and proof_of_maxAreaLinear_safety_wit_5: "maxAreaLinear_safety_wit_5"
  and proof_of_maxAreaLinear_safety_wit_6: "maxAreaLinear_safety_wit_6"
  and proof_of_maxAreaLinear_safety_wit_7: "maxAreaLinear_safety_wit_7"
  and proof_of_maxAreaLinear_safety_wit_8: "maxAreaLinear_safety_wit_8"
  and proof_of_maxAreaLinear_safety_wit_9: "maxAreaLinear_safety_wit_9"
  and proof_of_maxAreaLinear_safety_wit_10: "maxAreaLinear_safety_wit_10"
  and proof_of_maxAreaLinear_safety_wit_11: "maxAreaLinear_safety_wit_11"
  and proof_of_maxAreaLinear_safety_wit_12: "maxAreaLinear_safety_wit_12"
  and proof_of_maxAreaLinear_safety_wit_13: "maxAreaLinear_safety_wit_13"
  and proof_of_maxAreaLinear_safety_wit_14: "maxAreaLinear_safety_wit_14"
  and proof_of_maxAreaLinear_safety_wit_15: "maxAreaLinear_safety_wit_15"
  and proof_of_maxAreaLinear_entail_wit_1: "maxAreaLinear_entail_wit_1"
  and proof_of_maxAreaLinear_entail_wit_2_1: "maxAreaLinear_entail_wit_2_1"
  and proof_of_maxAreaLinear_entail_wit_2_2: "maxAreaLinear_entail_wit_2_2"
  and proof_of_maxAreaLinear_entail_wit_2_3: "maxAreaLinear_entail_wit_2_3"
  and proof_of_maxAreaLinear_entail_wit_2_4: "maxAreaLinear_entail_wit_2_4"
  and proof_of_maxAreaLinear_entail_wit_3_1: "maxAreaLinear_entail_wit_3_1"
  and proof_of_maxAreaLinear_entail_wit_3_2: "maxAreaLinear_entail_wit_3_2"
  and proof_of_maxAreaLinear_return_wit_1: "maxAreaLinear_return_wit_1"
  and proof_of_maxAreaLinear_partial_solve_wit_1: "maxAreaLinear_partial_solve_wit_1"
  and proof_of_maxAreaLinear_partial_solve_wit_2: "maxAreaLinear_partial_solve_wit_2"
  and proof_of_maxAreaLinear_partial_solve_wit_3: "maxAreaLinear_partial_solve_wit_3"
  and proof_of_maxAreaLinear_partial_solve_wit_4: "maxAreaLinear_partial_solve_wit_4"
  and proof_of_maxAreaLinear_partial_solve_wit_5: "maxAreaLinear_partial_solve_wit_5"
  and proof_of_maxAreaLinear_partial_solve_wit_6: "maxAreaLinear_partial_solve_wit_6"

end
