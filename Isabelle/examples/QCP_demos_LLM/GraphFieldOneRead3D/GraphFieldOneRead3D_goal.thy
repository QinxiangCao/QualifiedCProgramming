theory GraphFieldOneRead3D_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_array3.array3_strategy_goal" "Strategy_array2.array2_strategy_goal" "GraphFieldOneRead3D_c_program"
begin

named_theorems GraphFieldOneRead3D_goal_vc_proofs "Primary VC proofs"

locale GraphFieldOneRead3D_goal_Operations = QCP32BE_Operations  + CEnv GraphFieldOneRead3D_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> GraphFieldOneRead3D_c_program.ProgramCEnv"

abbreviation touch_graph_one_read_safety_wit_1 :: "bool" where
  "touch_graph_one_read_safety_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int).
      (((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''value'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_graph_one_read_safety_wit_2 :: "bool" where
  "touch_graph_one_read_safety_wit_2 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int).
      (((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''value'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_graph_one_read_safety_wit_3 :: "bool" where
  "touch_graph_one_read_safety_wit_3 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int).
      (((Zlength cubes) = 2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''value'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''box'') # PTR |-> box)
  ** (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation touch_graph_one_read_return_wit_1 :: "bool" where
  "touch_graph_one_read_return_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int).
      (((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)))))"

abbreviation touch_graph_one_read_partial_solve_wit_1 :: "bool" where
  "touch_graph_one_read_partial_solve_wit_1 \<equiv>
    (\<forall> (cubes::(((int list) list) list)) (box::int) default__List_Z default__List__List_Z.
      (((Zlength cubes) = 2) \<longrightarrow>
      ((  (IntArray3.full (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (2::int) (3::int) (4::int) cubes)) |-- (  \<lceil>((Zlength cubes) = 2)\<rceil>\<^sub>p
  &&  (((((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (0 * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))) + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (0::int) (Znth 0 (Znth 0 cubes default__List__List_Z) default__List_Z) (0::int) :: int))
  ** (IntArray.missing_i (((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (0 * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) + (0 * ((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4))) (0::int) (0::int) (4::int) (Znth 0 (Znth 0 cubes default__List__List_Z) default__List_Z))
  ** (IntArray2.missing_i ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') + (0 * (((sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)) * 4) * 3))) (0::int) (0::int) (3::int) (4::int) (Znth 0 cubes default__List__List_Z))
  ** (IntArray3.missing_i (field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (box) (COT_base (FET_struct ''GraphBox'')) ''graph'') (0::int) (0::int) (2::int) (3::int) (4::int) cubes)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Zlength", "replace_Znth", "IntArray.full", "Znth", "IntArray.missing_i", "IntArray2.missing_i", "IntArray2.full", "IntArray3.missing_i", "IntArray3.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + GraphFieldOneRead3D_goal_Operations  + qcp_strategy_1: array3_strategy_goal.array3_Strategy_Correct  + qcp_strategy_2: array2_strategy_goal.array2_Strategy_Correct 
+
  assumes proof_of_touch_graph_one_read_safety_wit_1: "touch_graph_one_read_safety_wit_1"
  and proof_of_touch_graph_one_read_safety_wit_2: "touch_graph_one_read_safety_wit_2"
  and proof_of_touch_graph_one_read_safety_wit_3: "touch_graph_one_read_safety_wit_3"
  and proof_of_touch_graph_one_read_return_wit_1: "touch_graph_one_read_return_wit_1"
  and proof_of_touch_graph_one_read_partial_solve_wit_1: "touch_graph_one_read_partial_solve_wit_1"

end
