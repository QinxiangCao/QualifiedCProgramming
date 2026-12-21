theory P008_1537B_bad_boy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P008_1537B_bad_boy_lib"
begin

named_theorems P008_1537B_bad_boy_goal_vc_proofs "Primary VC proofs"

locale P008_1537B_bad_boy_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''m'') m)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''i'') i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''j'') j)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (4::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''m'') m)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''i'') i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''j'') j)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (Int64Array.undef_full out (4::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (Int64Array.undef_seg out (1::int) (4::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''m'') m)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''i'') i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''j'') j)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (Int64Array.undef_seg out (1::int) (4::int))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''m'') m)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''i'') i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''j'') j)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (Int64Array.undef_seg out ((1::int) + 1) (4::int))
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''m'') m)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''i'') i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''j'') j)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (Int64Array.undef_seg out (((1::int) + 1) + 1) (4::int))
  ** (store_int64 (out + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) n)
  ** (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''m'') m)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''i'') i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''j'') j)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (Int64Array.undef_seg out ((((1::int) + 1) + 1) + 1) (4::int))
  ** (store_int64 (out + (3 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) m)
  ** (store_int64 (out + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) n)
  ** (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)) |-- (  EX p::(int * int). EX q::(int * int).
  \<lceil>(Spec n m start p q)\<rceil>\<^sub>p
  &&  (Int64Array.full out (4::int) ((zpair_fst p :: int) # ((zpair_snd p :: int) # ((zpair_fst q :: int) # ((zpair_snd q :: int) # ([] :: int list))))))))))) \<or>
(
(\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= INT64_MAX) \<longrightarrow>
      (n <= INT64_MAX) \<longrightarrow>
      (m <= INT64_MAX) \<longrightarrow>
      (1 >= INT64_MIN) \<longrightarrow>
      (n >= INT64_MIN) \<longrightarrow>
      (m >= INT64_MIN) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (out + (3 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) m)
  ** (store_int64 (out + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) n)
  ** (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)) |-- (  EX p::(int * int). EX q::(int * int).
  \<lceil>(Spec n m start p q)\<rceil>\<^sub>p
  &&  (Int64Array.full out (4::int) ((zpair_fst p :: int) # ((zpair_snd p :: int) # ((zpair_fst q :: int) # ((zpair_snd q :: int) # ([] :: int list)))))))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (Int64Array.undef_full out (4::int))) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(i = (zpair_fst start :: int))\<rceil>\<^sub>p &&
  \<lceil>(j = (zpair_snd start :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p
  &&  (undef_store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_seg out (1::int) (4::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (Int64Array.undef_seg out (1::int) (4::int))) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(i = (zpair_fst start :: int))\<rceil>\<^sub>p &&
  \<lceil>(j = (zpair_snd start :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p
  &&  (undef_store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_seg out ((1::int) + 1) (4::int))
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (Int64Array.undef_seg out ((1::int) + 1) (4::int))
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(i = (zpair_fst start :: int))\<rceil>\<^sub>p &&
  \<lceil>(j = (zpair_snd start :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p
  &&  (undef_store_int64 (out + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_missing_i out (2::int) ((1::int) + 1) (4::int))
  ** (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (start::(int * int)) (n::int) (m::int) (i::int) (j::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 1000000000) \<longrightarrow>
      (i = (zpair_fst start :: int)) \<longrightarrow>
      (j = (zpair_snd start :: int)) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= m) \<longrightarrow>
      ((  (Int64Array.undef_seg out (((1::int) + 1) + 1) (4::int))
  ** (store_int64 (out + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) n)
  ** (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(i = (zpair_fst start :: int))\<rceil>\<^sub>p &&
  \<lceil>(j = (zpair_snd start :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= m)\<rceil>\<^sub>p
  &&  (undef_store_int64 (out + (3 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))))
  ** (Int64Array.undef_missing_i out (3::int) (((1::int) + 1) + 1) (4::int))
  ** (store_int64 (out + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) n)
  ** (store_int64 (out + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)
  ** (store_int64 (out + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) 1)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Int64Array.undef_missing_i", "INT64_MIN", "INT64_MAX", "Int64Array.full", "Spec", "Int64Array.undef_seg", "Int64Array.undef_full", "zpair_snd", "zpair_fst"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P008_1537B_bad_boy_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_safety_wit_6: "solver_safety_wit_6"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"

end
