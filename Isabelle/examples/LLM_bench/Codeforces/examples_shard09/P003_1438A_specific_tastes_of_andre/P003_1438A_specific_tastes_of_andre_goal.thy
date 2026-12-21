theory P003_1438A_specific_tastes_of_andre_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P003_1438A_specific_tastes_of_andre_lib"
begin

named_theorems P003_1438A_specific_tastes_of_andre_goal_vc_proofs "Primary VC proofs"

locale P003_1438A_specific_tastes_of_andre_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((  (IntArray.undef_full out n)) |-- (  EX written::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength written) = 0)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k written 0) = 1)))\<rceil>\<^sub>p
  &&  (IntArray.seg out (0::int) (0::int) written)
  ** (IntArray.undef_seg out (0::int) n)))))) \<or>
(
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id449::int. (((0 <= k_id449) & (k_id449 < 0)) \<longrightarrow> ((Znth k_id449 ([] :: int list) 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength ([] :: int list)) = 0)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k ([] :: int list) 0) = 1)))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      ((Zlength ([] :: int list)) = 0)))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)) |-- (  EX written_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength written_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id452::int. (((0 <= k_id452) & (k_id452 < (i + 1))) \<longrightarrow> ((Znth k_id452 written_2 0) = 1)))\<rceil>\<^sub>p
  &&  (IntArray.seg out (0::int) (i + 1) written_2)
  ** (IntArray.undef_seg out (i + 1) n)))))) \<or>
(
(\<forall> (n::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k_id453::int. (((0 <= k_id453) & (k_id453 < i)) \<longrightarrow> ((Znth k_id453 written 0) = 1))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id454::int. (((0 <= k_id454) & (k_id454 < (i + 1))) \<longrightarrow> ((Znth k_id454 (written @ ((1::int) # ([] :: int list))) 0) = 1)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (written @ ((1::int) # ([] :: int list)))) = (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      (\<forall> k_id456::int. (((0 <= k_id456) & (k_id456 < (i + 1))) \<longrightarrow> ((Znth k_id456 (written @ ((1::int) # ([] :: int list))) 0) = 1)))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (n::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((Zlength (written @ ((1::int) # ([] :: int list)))) = (i + 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  EX out_spec::(int list).
  \<lceil>(Spec n out_spec)\<rceil>\<^sub>p
  &&  (IntArray.full out n out_spec)))))) \<or>
(
(\<forall> (n::int) (written::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k_id459::int. (((0 <= k_id459) & (k_id459 < i)) \<longrightarrow> ((Znth k_id459 written 0) = 1))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n written)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (written::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      (Spec n written)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength written) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k written 0) = 1))) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength written) = i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id462::int. (((0 <= k_id462) & (k_id462 < i)) \<longrightarrow> ((Znth k_id462 written 0) = 1)))\<rceil>\<^sub>p
  &&  ((out + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg out (i + 1) n)
  ** (IntArray.seg out (0::int) i written)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.full", "Spec", "IntArray.undef_seg", "IntArray.seg", "Zlength", "IntArray.undef_full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P003_1438A_specific_tastes_of_andre_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"

end
