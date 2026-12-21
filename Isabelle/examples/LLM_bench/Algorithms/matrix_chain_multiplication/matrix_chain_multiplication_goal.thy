theory matrix_chain_multiplication_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "matrix_chain_multiplication_lib"
begin

named_theorems matrix_chain_multiplication_goal_vc_proofs "Primary VC proofs"

locale matrix_chain_multiplication_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation matrixChainMinCost_safety_wit_1 :: "bool" where
  "matrixChainMinCost_safety_wit_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_2 :: "bool" where
  "matrixChainMinCost_safety_wit_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) i cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') i (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((matrix_count * matrix_count) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (matrix_count * matrix_count))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_3 :: "bool" where
  "matrixChainMinCost_safety_wit_3 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) i cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') i (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_4 :: "bool" where
  "matrixChainMinCost_safety_wit_4 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (i + 1) (cost_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (i + 1) (matrix_count * matrix_count))
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_5 :: "bool" where
  "matrixChainMinCost_safety_wit_5 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (i + 1) (cost_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (i + 1) (matrix_count * matrix_count))
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_6 :: "bool" where
  "matrixChainMinCost_safety_wit_6 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i >= (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) i cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') i (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_7 :: "bool" where
  "matrixChainMinCost_safety_wit_7 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''left'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_8 :: "bool" where
  "matrixChainMinCost_safety_wit_8 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left + chain_length) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left + chain_length))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_9 :: "bool" where
  "matrixChainMinCost_safety_wit_9 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((left + chain_length) - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((left + chain_length) - 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_10 :: "bool" where
  "matrixChainMinCost_safety_wit_10 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left + chain_length) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left + chain_length))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_11 :: "bool" where
  "matrixChainMinCost_safety_wit_11 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''right'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_12 :: "bool" where
  "matrixChainMinCost_safety_wit_12 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_13 :: "bool" where
  "matrixChainMinCost_safety_wit_13 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0)))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_14 :: "bool" where
  "matrixChainMinCost_safety_wit_14 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((right + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (right + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_15 :: "bool" where
  "matrixChainMinCost_safety_wit_15 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_16 :: "bool" where
  "matrixChainMinCost_safety_wit_16 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_17 :: "bool" where
  "matrixChainMinCost_safety_wit_17 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_18 :: "bool" where
  "matrixChainMinCost_safety_wit_18 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((((left + 1) * matrix_count) + right) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((left + 1) * matrix_count) + right))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_19 :: "bool" where
  "matrixChainMinCost_safety_wit_19 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((left + 1) * matrix_count) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((left + 1) * matrix_count))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_20 :: "bool" where
  "matrixChainMinCost_safety_wit_20 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_21 :: "bool" where
  "matrixChainMinCost_safety_wit_21 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((left * matrix_count) + left) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((left * matrix_count) + left))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_22 :: "bool" where
  "matrixChainMinCost_safety_wit_22 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left * matrix_count) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left * matrix_count))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_23 :: "bool" where
  "matrixChainMinCost_safety_wit_23 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_24 :: "bool" where
  "matrixChainMinCost_safety_wit_24 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_25 :: "bool" where
  "matrixChainMinCost_safety_wit_25 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_26 :: "bool" where
  "matrixChainMinCost_safety_wit_26 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''split'') # INT |->_)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> (((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_27 :: "bool" where
  "matrixChainMinCost_safety_wit_27 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''split'') # INT |->_)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> (((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_28 :: "bool" where
  "matrixChainMinCost_safety_wit_28 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_29 :: "bool" where
  "matrixChainMinCost_safety_wit_29 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0)))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_30 :: "bool" where
  "matrixChainMinCost_safety_wit_30 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((right + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (right + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_31 :: "bool" where
  "matrixChainMinCost_safety_wit_31 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_32 :: "bool" where
  "matrixChainMinCost_safety_wit_32 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((split + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (split + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_33 :: "bool" where
  "matrixChainMinCost_safety_wit_33 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + right) cost_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + right) cost_l 0)))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_34 :: "bool" where
  "matrixChainMinCost_safety_wit_34 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((((split + 1) * matrix_count) + right) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((split + 1) * matrix_count) + right))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_35 :: "bool" where
  "matrixChainMinCost_safety_wit_35 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((split + 1) * matrix_count) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((split + 1) * matrix_count))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_36 :: "bool" where
  "matrixChainMinCost_safety_wit_36 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((split + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (split + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_37 :: "bool" where
  "matrixChainMinCost_safety_wit_37 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((left * matrix_count) + split) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((left * matrix_count) + split))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_38 :: "bool" where
  "matrixChainMinCost_safety_wit_38 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left * matrix_count) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left * matrix_count))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_39 :: "bool" where
  "matrixChainMinCost_safety_wit_39 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_40 :: "bool" where
  "matrixChainMinCost_safety_wit_40 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_41 :: "bool" where
  "matrixChainMinCost_safety_wit_41 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_42 :: "bool" where
  "matrixChainMinCost_safety_wit_42 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate < best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> candidate)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((split + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (split + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_43 :: "bool" where
  "matrixChainMinCost_safety_wit_43 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate < best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> candidate)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_44 :: "bool" where
  "matrixChainMinCost_safety_wit_44 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate >= best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((split + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (split + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_45 :: "bool" where
  "matrixChainMinCost_safety_wit_45 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate >= best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''split'') # INT |-> split)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_46 :: "bool" where
  "matrixChainMinCost_safety_wit_46 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(((left * matrix_count) + right) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((left * matrix_count) + right))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_47 :: "bool" where
  "matrixChainMinCost_safety_wit_47 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left * matrix_count) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left * matrix_count))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_48 :: "bool" where
  "matrixChainMinCost_safety_wit_48 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (replace_Znth ((left * matrix_count) + right) best cost_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((left + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_49 :: "bool" where
  "matrixChainMinCost_safety_wit_49 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (replace_Znth ((left * matrix_count) + right) best cost_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_50 :: "bool" where
  "matrixChainMinCost_safety_wit_50 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((chain_length + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (chain_length + 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_51 :: "bool" where
  "matrixChainMinCost_safety_wit_51 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''chain_length'') # INT |-> chain_length)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_52 :: "bool" where
  "matrixChainMinCost_safety_wit_52 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''result'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>((matrix_count - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (matrix_count - 1))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_safety_wit_53 :: "bool" where
  "matrixChainMinCost_safety_wit_53 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''result'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dimensions'') # PTR |-> dimensions)
  ** ((cenv_variable_address qcp_selected_env ''matrix_count'') # INT |-> matrix_count)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_entail_wit_1 :: "bool" where
  "matrixChainMinCost_entail_wit_1 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)) |-- (  EX cost_l::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = 0)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (0::int) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))) |-- (  \<lceil>(Forall ((=) (0::int) :: (int => bool)) ([] :: int list))\<rceil>\<^sub>p &&
  \<lceil>((Zlength ([] :: int list)) = 0)\<rceil>\<^sub>p
  &&  (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int)))))))"

abbreviation matrixChainMinCost_entail_wit_1_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))) |-- (  \<lceil>(Forall ((=) (0::int) :: (int => bool)) ([] :: int list))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_entail_wit_1_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))) |-- (  \<lceil>((Zlength ([] :: int list)) = 0)\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_entail_wit_1_split_goal_spatial :: "bool" where
  "matrixChainMinCost_entail_wit_1_split_goal_spatial \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))) |-- (  (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_entail_wit_2 :: "bool" where
  "matrixChainMinCost_entail_wit_2 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (i + 1) (cost_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (i + 1) (matrix_count * matrix_count))
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) (i + 1) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (i + 1) (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Forall ((=) (0::int) :: (int => bool)) (cost_l @ ((0::int) # ([] :: int list))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (cost_l @ ((0::int) # ([] :: int list)))) = (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_2_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) (cost_l @ ((0::int) # ([] :: int list))))))"

abbreviation matrixChainMinCost_entail_wit_2_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((Zlength (cost_l @ ((0::int) # ([] :: int list)))) = (i + 1))))"

abbreviation matrixChainMinCost_entail_wit_3 :: "bool" where
  "matrixChainMinCost_entail_wit_3 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i >= (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) i cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') i (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLengthsComplete dimensions_l cost_l_2 matrix_count (2::int))\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i >= (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainLengthsComplete dimensions_l cost_l matrix_count (2::int))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_3_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i >= (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count (2::int))))"

abbreviation matrixChainMinCost_entail_wit_3_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i >= (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l)))"

abbreviation matrixChainMinCost_entail_wit_3_split_goal_3 :: "bool" where
  "matrixChainMinCost_entail_wit_3_split_goal_3 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i >= (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l)))"

abbreviation matrixChainMinCost_entail_wit_4 :: "bool" where
  "matrixChainMinCost_entail_wit_4 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((matrix_count - chain_length) + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l_2 matrix_count chain_length (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_4_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length (0::int))))"

abbreviation matrixChainMinCost_entail_wit_5 :: "bool" where
  "matrixChainMinCost_entail_wit_5 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(((left + chain_length) - 1) = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((left + chain_length) - 1) < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + left))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + left) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((left + 1) * matrix_count) + ((left + chain_length) - 1)))\<rceil>\<^sub>p &&
  \<lceil>((((left + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((left + chain_length) - 1) + 1))\<rceil>\<^sub>p &&
  \<lceil>((((left + chain_length) - 1) + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + left) cost_l_2 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + left) cost_l_2 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l_2 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l_2 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (left + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (left + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + chain_length) - 1) + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l_2 matrix_count chain_length left)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Znth (((left + chain_length) - 1) + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (left + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (left + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + left) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((((left + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + left) < (matrix_count * matrix_count))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((Znth (((left + chain_length) - 1) + 1) dimensions_l 0) <= 100)))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_3 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_3 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100)))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_4 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_4 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0))))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_5 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_5 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100)))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_6 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_6 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0))))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_7 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_7 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0) <= 7000000)))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_8 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_8 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0))))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_9 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_9 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000)))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_10 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_10 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0))))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_11 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_11 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((((left + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))))"

abbreviation matrixChainMinCost_entail_wit_5_split_goal_12 :: "bool" where
  "matrixChainMinCost_entail_wit_5_split_goal_12 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) <= matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count))))"

abbreviation matrixChainMinCost_entail_wit_6 :: "bool" where
  "matrixChainMinCost_entail_wit_6 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left (left + 1) (((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (left + 1) (((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))) <= 7000000)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_6_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (left + 1) (((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))))))"

abbreviation matrixChainMinCost_entail_wit_6_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_6_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((((Znth ((left * matrix_count) + left) cost_l 0) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (left + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))) <= 7000000)))"

abbreviation matrixChainMinCost_entail_wit_7 :: "bool" where
  "matrixChainMinCost_entail_wit_7 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= split)\<rceil>\<^sub>p &&
  \<lceil>(split < right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + split))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + split) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((split + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + split) cost_l_2 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + split) cost_l_2 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((split + 1) * matrix_count) + right) cost_l_2 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((split + 1) * matrix_count) + right) cost_l_2 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (split + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (split + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left split best)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Znth (((left + chain_length) - 1) + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (split + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (split + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + split) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((((split + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + split) < (matrix_count * matrix_count))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((Znth (((left + chain_length) - 1) + 1) dimensions_l 0) <= 100)))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_3 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_3 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100)))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_4 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_4 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0))))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_5 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_5 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100)))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_6 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_6 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0))))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_7 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_7 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0) <= 7000000)))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_8 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_8 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0))))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_9 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_9 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000)))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_10 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_10 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0))))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_11 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_11 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((((split + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))))"

abbreviation matrixChainMinCost_entail_wit_7_split_goal_12 :: "bool" where
  "matrixChainMinCost_entail_wit_7_split_goal_12 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split < right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count))))"

abbreviation matrixChainMinCost_entail_wit_8 :: "bool" where
  "matrixChainMinCost_entail_wit_8 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= split)\<rceil>\<^sub>p &&
  \<lceil>(split < right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitCandidate dimensions_l cost_l_2 matrix_count left right split (((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + right) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (right + 1) dimensions_l 0))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left split best)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainSplitCandidate dimensions_l cost_l matrix_count left ((left + chain_length) - 1) split (((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))) <= 7000000)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_8_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_8_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left ((left + chain_length) - 1) split (((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))))))"

abbreviation matrixChainMinCost_entail_wit_8_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_8_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((((Znth ((left * matrix_count) + split) cost_l 0) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l 0)) + (((Znth left dimensions_l 0) * (Znth (split + 1) dimensions_l 0)) * (Znth (((left + chain_length) - 1) + 1) dimensions_l 0))) <= 7000000)))"

abbreviation matrixChainMinCost_entail_wit_9_1 :: "bool" where
  "matrixChainMinCost_entail_wit_9_1 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate < best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) <= right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= candidate)\<rceil>\<^sub>p &&
  \<lceil>(candidate <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left (split + 1) candidate)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate < best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) candidate)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_9_1_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_9_1_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate < best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) candidate)))"

abbreviation matrixChainMinCost_entail_wit_9_2 :: "bool" where
  "matrixChainMinCost_entail_wit_9_2 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate >= best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) <= right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left (split + 1) best)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate >= best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) best)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_9_2_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_9_2_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int) (candidate::int).
      ((candidate >= best) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= candidate) \<longrightarrow>
      (candidate <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) best)))"

abbreviation matrixChainMinCost_entail_wit_10 :: "bool" where
  "matrixChainMinCost_entail_wit_10 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split >= right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left right best)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainIntervalMinimum dimensions_l left right best)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split >= right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainIntervalMinimum dimensions_l left ((left + chain_length) - 1) best)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left ((left + chain_length) - 1) best)\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_10_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_10_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split >= right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left ((left + chain_length) - 1) best)))"

abbreviation matrixChainMinCost_entail_wit_10_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_10_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split >= right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left ((left + chain_length) - 1) best)))"

abbreviation matrixChainMinCost_entail_wit_10_split_goal_3 :: "bool" where
  "matrixChainMinCost_entail_wit_10_split_goal_3 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((split >= right) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split <= right) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      (((left * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))))"

abbreviation matrixChainMinCost_entail_wit_11 :: "bool" where
  "matrixChainMinCost_entail_wit_11 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (replace_Znth ((left * matrix_count) + right) best cost_l :: (int list)))
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= ((matrix_count - chain_length) + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l_2 matrix_count chain_length (left + 1))\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainLeftComplete dimensions_l (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list)) matrix_count chain_length (left + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list))) = (matrix_count * matrix_count))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_11_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_11_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list)) matrix_count chain_length (left + 1))))"

abbreviation matrixChainMinCost_entail_wit_11_split_goal_2 :: "bool" where
  "matrixChainMinCost_entail_wit_11_split_goal_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list)))))"

abbreviation matrixChainMinCost_entail_wit_11_split_goal_3 :: "bool" where
  "matrixChainMinCost_entail_wit_11_split_goal_3 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list)))))"

abbreviation matrixChainMinCost_entail_wit_11_split_goal_4 :: "bool" where
  "matrixChainMinCost_entail_wit_11_split_goal_4 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((Zlength (replace_Znth ((left * matrix_count) + ((left + chain_length) - 1)) best cost_l :: (int list))) = (matrix_count * matrix_count))))"

abbreviation matrixChainMinCost_entail_wit_12 :: "bool" where
  "matrixChainMinCost_entail_wit_12 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  EX cost_l_2::(int list).
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l_2) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (chain_length + 1))\<rceil>\<^sub>p &&
  \<lceil>((chain_length + 1) <= (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l_2)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (chain_length + 1))\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLengthsComplete dimensions_l cost_l_2 matrix_count (chain_length + 1))\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatrixChainLengthsComplete dimensions_l cost_l matrix_count (chain_length + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation matrixChainMinCost_entail_wit_12_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_12_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int).
      (((left + chain_length) > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= ((matrix_count - chain_length) + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count (chain_length + 1))))"

abbreviation matrixChainMinCost_entail_wit_13 :: "bool" where
  "matrixChainMinCost_entail_wit_13 \<equiv>
    (
(\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> matrix_count)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(MatrixChainOptimalCost dimensions_l matrix_count (Znth (matrix_count - 1) cost_l 0))\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |->_)))))) \<or>
(
(\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(MatrixChainOptimalCost dimensions_l matrix_count (Znth (matrix_count - 1) cost_l 0))\<rceil>\<^sub>p
  &&  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int)))))))"

abbreviation matrixChainMinCost_entail_wit_13_split_goal_1 :: "bool" where
  "matrixChainMinCost_entail_wit_13_split_goal_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(MatrixChainOptimalCost dimensions_l matrix_count (Znth (matrix_count - 1) cost_l 0))\<rceil>\<^sub>p))))"

abbreviation matrixChainMinCost_entail_wit_13_split_goal_spatial :: "bool" where
  "matrixChainMinCost_entail_wit_13_split_goal_spatial \<equiv>
    (\<forall> (dimensions_l::(int list)) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''cost'') (64::int))))))"

abbreviation matrixChainMinCost_return_wit_1 :: "bool" where
  "matrixChainMinCost_return_wit_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (result::int).
      ((MatrixChainOptimalCost dimensions_l matrix_count result) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)) |-- (  \<lceil>(MatrixChainOptimalCost dimensions_l matrix_count result)\<rceil>\<^sub>p
  &&  (IntArray.full dimensions (matrix_count + 1) dimensions_l)))))"

abbreviation matrixChainMinCost_partial_solve_wit_1 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_1 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (i::int).
      ((i < (matrix_count * matrix_count)) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      ((Zlength cost_l) = i) \<longrightarrow>
      (Forall ((=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) i cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') i (matrix_count * matrix_count))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(i < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = i)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''cost'') + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (i + 1) (matrix_count * matrix_count))
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''cost'') (0::int) i cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_2 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_2 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + left))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + left) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((left + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + left) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (left + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (left + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''cost'') + (((left * matrix_count) + left) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((left * matrix_count) + left) cost_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''cost'') ((left * matrix_count) + left) (0::int) (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_3 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_3 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + left))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + left) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((left + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + left) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (left + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (left + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''cost'') + ((((left + 1) * matrix_count) + right) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (((left + 1) * matrix_count) + right) cost_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''cost'') (((left + 1) * matrix_count) + right) (0::int) (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_4 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_4 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + left))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + left) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((left + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + left) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (left + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (left + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)\<rceil>\<^sub>p
  &&  ((dimensions + (left * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth left dimensions_l 0))
  ** (IntArray.missing_i dimensions left (0::int) (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_5 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_5 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + left))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + left) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((left + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + left) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (left + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (left + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)\<rceil>\<^sub>p
  &&  ((dimensions + ((left + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (left + 1) dimensions_l 0))
  ** (IntArray.missing_i dimensions (left + 1) (0::int) (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_6 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_6 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= ((left * matrix_count) + left)) \<longrightarrow>
      (((left * matrix_count) + left) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((left + 1) * matrix_count) + right)) \<longrightarrow>
      ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (left + 1)) \<longrightarrow>
      ((left + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + left) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (left + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (left + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + left))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + left) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((left + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (left + 1))\<rceil>\<^sub>p &&
  \<lceil>((left + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + left) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + left) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((left + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((left + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (left + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (left + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)\<rceil>\<^sub>p
  &&  ((dimensions + ((right + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (right + 1) dimensions_l 0))
  ** (IntArray.missing_i dimensions (right + 1) (0::int) (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_7 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_7 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= split)\<rceil>\<^sub>p &&
  \<lceil>(split < right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + split))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + split) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((split + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + split) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (split + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (split + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''cost'') + (((left * matrix_count) + split) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((left * matrix_count) + split) cost_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''cost'') ((left * matrix_count) + split) (0::int) (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_8 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_8 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= split)\<rceil>\<^sub>p &&
  \<lceil>(split < right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + split))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + split) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((split + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + split) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (split + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (split + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''cost'') + ((((split + 1) * matrix_count) + right) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (((split + 1) * matrix_count) + right) cost_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''cost'') (((split + 1) * matrix_count) + right) (0::int) (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_9 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_9 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= split)\<rceil>\<^sub>p &&
  \<lceil>(split < right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + split))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + split) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((split + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + split) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (split + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (split + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)\<rceil>\<^sub>p
  &&  ((dimensions + (left * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth left dimensions_l 0))
  ** (IntArray.missing_i dimensions left (0::int) (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_10 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_10 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= split)\<rceil>\<^sub>p &&
  \<lceil>(split < right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + split))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + split) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((split + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + split) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (split + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (split + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)\<rceil>\<^sub>p
  &&  ((dimensions + ((split + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (split + 1) dimensions_l 0))
  ** (IntArray.missing_i dimensions (split + 1) (0::int) (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_11 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_11 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (split::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      ((left + 1) <= split) \<longrightarrow>
      (split < right) \<longrightarrow>
      (0 <= ((left * matrix_count) + split)) \<longrightarrow>
      (((left * matrix_count) + split) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (((split + 1) * matrix_count) + right)) \<longrightarrow>
      ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left < (matrix_count + 1)) \<longrightarrow>
      (0 <= (split + 1)) \<longrightarrow>
      ((split + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= (right + 1)) \<longrightarrow>
      ((right + 1) < (matrix_count + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (0 <= (Znth ((left * matrix_count) + split) cost_l 0)) \<longrightarrow>
      ((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000) \<longrightarrow>
      (0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0)) \<longrightarrow>
      ((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000) \<longrightarrow>
      (1 <= (Znth left dimensions_l 0)) \<longrightarrow>
      ((Znth left dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (split + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (split + 1) dimensions_l 0) <= 100) \<longrightarrow>
      (1 <= (Znth (right + 1) dimensions_l 0)) \<longrightarrow>
      ((Znth (right + 1) dimensions_l 0) <= 100) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>((left + 1) <= split)\<rceil>\<^sub>p &&
  \<lceil>(split < right)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + split))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + split) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((split + 1) * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (split + 1))\<rceil>\<^sub>p &&
  \<lceil>((split + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (right + 1))\<rceil>\<^sub>p &&
  \<lceil>((right + 1) < (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth ((left * matrix_count) + split) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((left * matrix_count) + split) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth (((split + 1) * matrix_count) + right) cost_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (((split + 1) * matrix_count) + right) cost_l 0) <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth left dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth left dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (split + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (split + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (right + 1) dimensions_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (right + 1) dimensions_l 0) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)\<rceil>\<^sub>p
  &&  ((dimensions + ((right + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (right + 1) dimensions_l 0))
  ** (IntArray.missing_i dimensions (right + 1) (0::int) (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_12 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_12 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int) (left::int) (right::int) (best::int).
      ((1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= matrix_count) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      ((left + chain_length) <= matrix_count) \<longrightarrow>
      (right = ((left + chain_length) - 1)) \<longrightarrow>
      (left < right) \<longrightarrow>
      (right < matrix_count) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= 7000000) \<longrightarrow>
      (0 <= ((left * matrix_count) + right)) \<longrightarrow>
      (((left * matrix_count) + right) < (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) \<longrightarrow>
      (MatrixChainIntervalMinimum dimensions_l left right best) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>((left + chain_length) <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(right = ((left + chain_length) - 1))\<rceil>\<^sub>p &&
  \<lceil>(left < right)\<rceil>\<^sub>p &&
  \<lceil>(right < matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= 7000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * matrix_count) + right))\<rceil>\<^sub>p &&
  \<lceil>(((left * matrix_count) + right) < (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainIntervalMinimum dimensions_l left right best)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''cost'') + (((left * matrix_count) + right) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''cost'') ((left * matrix_count) + right) (0::int) (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

abbreviation matrixChainMinCost_partial_solve_wit_13 :: "bool" where
  "matrixChainMinCost_partial_solve_wit_13 \<equiv>
    (\<forall> (dimensions_l::(int list)) (dimensions::int) (matrix_count::int) (cost_l::(int list)) (chain_length::int).
      ((chain_length > matrix_count) \<longrightarrow>
      (1 <= matrix_count) \<longrightarrow>
      (matrix_count <= 8) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      ((Zlength cost_l) = (matrix_count * matrix_count)) \<longrightarrow>
      (2 <= chain_length) \<longrightarrow>
      (chain_length <= (matrix_count + 1)) \<longrightarrow>
      ((Zlength dimensions_l) = (matrix_count + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((>=) (100::int) :: (int => bool)) dimensions_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) cost_l) \<longrightarrow>
      (Forall ((>=) (7000000::int) :: (int => bool)) cost_l) \<longrightarrow>
      (1 <= chain_length) \<longrightarrow>
      (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) \<longrightarrow>
      ((  (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) cost_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))) |-- (  \<lceil>(chain_length > matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(1 <= matrix_count)\<rceil>\<^sub>p &&
  \<lceil>(matrix_count <= 8)\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength cost_l) = (matrix_count * matrix_count))\<rceil>\<^sub>p &&
  \<lceil>(2 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(chain_length <= (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength dimensions_l) = (matrix_count + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (100::int) :: (int => bool)) dimensions_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (7000000::int) :: (int => bool)) cost_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= chain_length)\<rceil>\<^sub>p &&
  \<lceil>(MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''cost'') + ((matrix_count - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (matrix_count - 1) cost_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''cost'') (matrix_count - 1) (0::int) (matrix_count * matrix_count) cost_l)
  ** (IntArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''cost'') (matrix_count * matrix_count) (64::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "MatrixChainOptimalCost", "replace_Znth", "MatrixChainIntervalMinimum", "MatrixChainSplitCandidate", "MatrixChainSplitMinimum", "MatrixChainLeftComplete", "MatrixChainLengthsComplete", "IntArray.undef_seg", "IntArray.seg", "(=)", "IntArray.full", "IntArray.undef_full", "(>=)", "(<=)", "List.list_all", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + matrix_chain_multiplication_goal_Operations 
+
  assumes proof_of_matrixChainMinCost_safety_wit_1: "matrixChainMinCost_safety_wit_1"
  and proof_of_matrixChainMinCost_safety_wit_2: "matrixChainMinCost_safety_wit_2"
  and proof_of_matrixChainMinCost_safety_wit_3: "matrixChainMinCost_safety_wit_3"
  and proof_of_matrixChainMinCost_safety_wit_4: "matrixChainMinCost_safety_wit_4"
  and proof_of_matrixChainMinCost_safety_wit_5: "matrixChainMinCost_safety_wit_5"
  and proof_of_matrixChainMinCost_safety_wit_6: "matrixChainMinCost_safety_wit_6"
  and proof_of_matrixChainMinCost_safety_wit_7: "matrixChainMinCost_safety_wit_7"
  and proof_of_matrixChainMinCost_safety_wit_8: "matrixChainMinCost_safety_wit_8"
  and proof_of_matrixChainMinCost_safety_wit_9: "matrixChainMinCost_safety_wit_9"
  and proof_of_matrixChainMinCost_safety_wit_10: "matrixChainMinCost_safety_wit_10"
  and proof_of_matrixChainMinCost_safety_wit_11: "matrixChainMinCost_safety_wit_11"
  and proof_of_matrixChainMinCost_safety_wit_12: "matrixChainMinCost_safety_wit_12"
  and proof_of_matrixChainMinCost_safety_wit_13: "matrixChainMinCost_safety_wit_13"
  and proof_of_matrixChainMinCost_safety_wit_14: "matrixChainMinCost_safety_wit_14"
  and proof_of_matrixChainMinCost_safety_wit_15: "matrixChainMinCost_safety_wit_15"
  and proof_of_matrixChainMinCost_safety_wit_16: "matrixChainMinCost_safety_wit_16"
  and proof_of_matrixChainMinCost_safety_wit_17: "matrixChainMinCost_safety_wit_17"
  and proof_of_matrixChainMinCost_safety_wit_18: "matrixChainMinCost_safety_wit_18"
  and proof_of_matrixChainMinCost_safety_wit_19: "matrixChainMinCost_safety_wit_19"
  and proof_of_matrixChainMinCost_safety_wit_20: "matrixChainMinCost_safety_wit_20"
  and proof_of_matrixChainMinCost_safety_wit_21: "matrixChainMinCost_safety_wit_21"
  and proof_of_matrixChainMinCost_safety_wit_22: "matrixChainMinCost_safety_wit_22"
  and proof_of_matrixChainMinCost_safety_wit_23: "matrixChainMinCost_safety_wit_23"
  and proof_of_matrixChainMinCost_safety_wit_24: "matrixChainMinCost_safety_wit_24"
  and proof_of_matrixChainMinCost_safety_wit_25: "matrixChainMinCost_safety_wit_25"
  and proof_of_matrixChainMinCost_safety_wit_26: "matrixChainMinCost_safety_wit_26"
  and proof_of_matrixChainMinCost_safety_wit_27: "matrixChainMinCost_safety_wit_27"
  and proof_of_matrixChainMinCost_safety_wit_28: "matrixChainMinCost_safety_wit_28"
  and proof_of_matrixChainMinCost_safety_wit_29: "matrixChainMinCost_safety_wit_29"
  and proof_of_matrixChainMinCost_safety_wit_30: "matrixChainMinCost_safety_wit_30"
  and proof_of_matrixChainMinCost_safety_wit_31: "matrixChainMinCost_safety_wit_31"
  and proof_of_matrixChainMinCost_safety_wit_32: "matrixChainMinCost_safety_wit_32"
  and proof_of_matrixChainMinCost_safety_wit_33: "matrixChainMinCost_safety_wit_33"
  and proof_of_matrixChainMinCost_safety_wit_34: "matrixChainMinCost_safety_wit_34"
  and proof_of_matrixChainMinCost_safety_wit_35: "matrixChainMinCost_safety_wit_35"
  and proof_of_matrixChainMinCost_safety_wit_36: "matrixChainMinCost_safety_wit_36"
  and proof_of_matrixChainMinCost_safety_wit_37: "matrixChainMinCost_safety_wit_37"
  and proof_of_matrixChainMinCost_safety_wit_38: "matrixChainMinCost_safety_wit_38"
  and proof_of_matrixChainMinCost_safety_wit_39: "matrixChainMinCost_safety_wit_39"
  and proof_of_matrixChainMinCost_safety_wit_40: "matrixChainMinCost_safety_wit_40"
  and proof_of_matrixChainMinCost_safety_wit_41: "matrixChainMinCost_safety_wit_41"
  and proof_of_matrixChainMinCost_safety_wit_42: "matrixChainMinCost_safety_wit_42"
  and proof_of_matrixChainMinCost_safety_wit_43: "matrixChainMinCost_safety_wit_43"
  and proof_of_matrixChainMinCost_safety_wit_44: "matrixChainMinCost_safety_wit_44"
  and proof_of_matrixChainMinCost_safety_wit_45: "matrixChainMinCost_safety_wit_45"
  and proof_of_matrixChainMinCost_safety_wit_46: "matrixChainMinCost_safety_wit_46"
  and proof_of_matrixChainMinCost_safety_wit_47: "matrixChainMinCost_safety_wit_47"
  and proof_of_matrixChainMinCost_safety_wit_48: "matrixChainMinCost_safety_wit_48"
  and proof_of_matrixChainMinCost_safety_wit_49: "matrixChainMinCost_safety_wit_49"
  and proof_of_matrixChainMinCost_safety_wit_50: "matrixChainMinCost_safety_wit_50"
  and proof_of_matrixChainMinCost_safety_wit_51: "matrixChainMinCost_safety_wit_51"
  and proof_of_matrixChainMinCost_safety_wit_52: "matrixChainMinCost_safety_wit_52"
  and proof_of_matrixChainMinCost_safety_wit_53: "matrixChainMinCost_safety_wit_53"
  and proof_of_matrixChainMinCost_entail_wit_1: "matrixChainMinCost_entail_wit_1"
  and proof_of_matrixChainMinCost_entail_wit_2: "matrixChainMinCost_entail_wit_2"
  and proof_of_matrixChainMinCost_entail_wit_3: "matrixChainMinCost_entail_wit_3"
  and proof_of_matrixChainMinCost_entail_wit_4: "matrixChainMinCost_entail_wit_4"
  and proof_of_matrixChainMinCost_entail_wit_5: "matrixChainMinCost_entail_wit_5"
  and proof_of_matrixChainMinCost_entail_wit_6: "matrixChainMinCost_entail_wit_6"
  and proof_of_matrixChainMinCost_entail_wit_7: "matrixChainMinCost_entail_wit_7"
  and proof_of_matrixChainMinCost_entail_wit_8: "matrixChainMinCost_entail_wit_8"
  and proof_of_matrixChainMinCost_entail_wit_9_1: "matrixChainMinCost_entail_wit_9_1"
  and proof_of_matrixChainMinCost_entail_wit_9_2: "matrixChainMinCost_entail_wit_9_2"
  and proof_of_matrixChainMinCost_entail_wit_10: "matrixChainMinCost_entail_wit_10"
  and proof_of_matrixChainMinCost_entail_wit_11: "matrixChainMinCost_entail_wit_11"
  and proof_of_matrixChainMinCost_entail_wit_12: "matrixChainMinCost_entail_wit_12"
  and proof_of_matrixChainMinCost_entail_wit_13: "matrixChainMinCost_entail_wit_13"
  and proof_of_matrixChainMinCost_return_wit_1: "matrixChainMinCost_return_wit_1"
  and proof_of_matrixChainMinCost_partial_solve_wit_1: "matrixChainMinCost_partial_solve_wit_1"
  and proof_of_matrixChainMinCost_partial_solve_wit_2: "matrixChainMinCost_partial_solve_wit_2"
  and proof_of_matrixChainMinCost_partial_solve_wit_3: "matrixChainMinCost_partial_solve_wit_3"
  and proof_of_matrixChainMinCost_partial_solve_wit_4: "matrixChainMinCost_partial_solve_wit_4"
  and proof_of_matrixChainMinCost_partial_solve_wit_5: "matrixChainMinCost_partial_solve_wit_5"
  and proof_of_matrixChainMinCost_partial_solve_wit_6: "matrixChainMinCost_partial_solve_wit_6"
  and proof_of_matrixChainMinCost_partial_solve_wit_7: "matrixChainMinCost_partial_solve_wit_7"
  and proof_of_matrixChainMinCost_partial_solve_wit_8: "matrixChainMinCost_partial_solve_wit_8"
  and proof_of_matrixChainMinCost_partial_solve_wit_9: "matrixChainMinCost_partial_solve_wit_9"
  and proof_of_matrixChainMinCost_partial_solve_wit_10: "matrixChainMinCost_partial_solve_wit_10"
  and proof_of_matrixChainMinCost_partial_solve_wit_11: "matrixChainMinCost_partial_solve_wit_11"
  and proof_of_matrixChainMinCost_partial_solve_wit_12: "matrixChainMinCost_partial_solve_wit_12"
  and proof_of_matrixChainMinCost_partial_solve_wit_13: "matrixChainMinCost_partial_solve_wit_13"

end
