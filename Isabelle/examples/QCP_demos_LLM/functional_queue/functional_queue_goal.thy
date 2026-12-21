theory functional_queue_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_sll.sll_lib" "Strategy_functional_queue.functional_queue_lib" "Strategy_sll.sll_strategy_goal" "Strategy_functional_queue.functional_queue_strategy_goal" "functional_queue_c_program"
begin

named_theorems functional_queue_goal_vc_proofs "Primary VC proofs"

locale functional_queue_goal_Operations = QCP32BE_Operations  + CEnv functional_queue_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> functional_queue_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(functional_queue_def_h_program.StructPredqueue functional_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(functional_queue_def_h_program.UndefStructPredqueue functional_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "functional_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "functional_queue_def_h_program.zero_record_queue"), ("make_record_queue", "functional_queue_def_h_program.make_record_queue"), ("queue_l1", "functional_queue_def_h_program.queue_l1"), ("queue_l2", "functional_queue_def_h_program.queue_l2"), ("StructPredlist", "(sll_def_h_program.StructPredlist functional_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist functional_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

abbreviation push_return_wit_1 :: "bool" where
  "push_return_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int) (x::int) (p_v::int) (retval::int) (retval_next::int) (retval_data::int).
      ((retval ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> p_v)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (p # PTR |-> retval)
  ** (sll p_v l)) |-- (  EX p_v_2::int.
  (p # PTR |-> p_v_2)
  ** (sll p_v_2 (x # l))))))"

abbreviation push_partial_solve_wit_1 :: "bool" where
  "push_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (p::int) (p_v::int).
      ((  (p # PTR |-> p_v)
  ** (sll p_v l)) |-- (  (p # PTR |-> p_v)
  ** (sll p_v l))))"

abbreviation pop_return_wit_1 :: "bool" where
  "pop_return_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (p::int) (y::int).
      ((  (sll y l)
  ** (p # PTR |-> y)) |-- (  EX p_v::int.
  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (p # PTR |-> p_v)
  ** (sll p_v l))))"

abbreviation pop_partial_solve_wit_1 :: "bool" where
  "pop_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (p::int) (p_v::int).
      ((  (p # PTR |-> p_v)
  ** (sll p_v (x # l))) |-- (  EX y::int.
  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (sll y l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** (p # PTR |-> p_v))))"

abbreviation pop_partial_solve_wit_2 :: "bool" where
  "pop_partial_solve_wit_2 \<equiv>
    (\<forall> (x::int) (l::(int list)) (p::int) (p_v::int) (y::int).
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (sll y l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** (p # PTR |-> y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (sll y l)
  ** (p # PTR |-> y))))"

abbreviation enqueue_entail_wit_1 :: "bool" where
  "enqueue_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX ql1::int. EX ql2::int. EX l1::(int list). EX l2::(int list).
  \<lceil>(l = (l1 @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2))))) \<or>
(
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX ql1::int. EX ql2::int. EX l1::(int list). EX l2::(int list).
  \<lceil>(l = (l1 @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2)))))"

abbreviation enqueue_return_wit_1 :: "bool" where
  "enqueue_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (ql1::int) (l1::(int list)) (l2::(int list)) (p_v::int).
      ((l = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> p_v)
  ** (sll p_v (x # l2))
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** (sll ql1 l1)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (x::int) (ql1::int) (l1::(int list)) (l2::(int list)) (p_v::int) (y::int).
      ((x <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (l = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  (sll y l2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> p_v)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** (sll ql1 l1)) |-- (  (store_queue q (l @ (x # ([] :: int list)))))))))"

abbreviation enqueue_return_wit_1_split_goal_spatial :: "bool" where
  "enqueue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (ql1::int) (l1::(int list)) (l2::(int list)) (p_v::int) (y::int).
      ((x <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (l = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  (sll y l2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p_v) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> p_v)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** (sll ql1 l1)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))"

abbreviation enqueue_partial_solve_wit_1 :: "bool" where
  "enqueue_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (q::int) (ql1::int) (ql2::int) (l1::(int list)) (l2::(int list)).
      ((l = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2)) |-- (  \<lceil>(l = (l1 @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql2 l2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** (sll ql1 l1)))))"

abbreviation dequeue_safety_wit_1 :: "bool" where
  "dequeue_safety_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (ql1::int) (ql2::int) (l1::(int list)) (l2::(int list)).
      (((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_safety_wit_2 :: "bool" where
  "dequeue_safety_wit_2 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (ql1::int) (ql2::int) (l1::(int list)) (l2::(int list)) (retval::int).
      ((ql1 = 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  (sll retval (rev l2 :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_entail_wit_1 :: "bool" where
  "dequeue_entail_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX ql1::int. EX ql2::int. EX l1::(int list). EX l2::(int list).
  \<lceil>((x # l) = (l1 @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX ql1::int. EX ql2::int. EX l1::(int list). EX l2::(int list).
  \<lceil>((x # l) = (l1 @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2)))))"

abbreviation dequeue_entail_wit_2 :: "bool" where
  "dequeue_entail_wit_2 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (ql1::int) (l1::(int list)) (l2::(int list)) (retval::int).
      ((ql1 = 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  (sll retval (rev l2 :: (int list)))
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> 0)
  ** (sll ql1 l1)) |-- (  EX rev_l2::(int list). EX ql1_2::int.
  \<lceil>((x # l) = rev_l2)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> 0)
  ** (sll ql1_2 rev_l2)))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (ql1::int) (l1::(int list)) (l2::(int list)).
      ((ql1 = 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  (sll ql1 l1)) |-- (  \<lceil>((rev l2 :: (int list)) = (x # l))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation dequeue_entail_wit_2_split_goal_1 :: "bool" where
  "dequeue_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (ql1::int) (l1::(int list)) (l2::(int list)).
      ((ql1 = 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  (sll ql1 l1)) |-- (  \<lceil>((rev l2 :: (int list)) = (x # l))\<rceil>\<^sub>p))))"

abbreviation dequeue_entail_wit_2_split_goal_spatial :: "bool" where
  "dequeue_entail_wit_2_split_goal_spatial \<equiv>
    (\<forall> (x::int) (l::(int list)) (ql1::int) (l1::(int list)) (l2::(int list)).
      ((ql1 = 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  (sll ql1 l1)) |-- (  TT && emp ))))"

abbreviation dequeue_entail_wit_3 :: "bool" where
  "dequeue_entail_wit_3 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (ql1::int) (ql2::int) (l1::(int list)) (l2::(int list)).
      ((ql1 ~= 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2)) |-- (  EX ql1_2::int. EX ql2_2::int. EX l1_tail::(int list). EX l2_2::(int list).
  \<lceil>(ql1_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>((x # l) = ((x # l1_tail) @ (rev l2_2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2_2)
  ** (sll ql1_2 (x # l1_tail))
  ** (sll ql2_2 l2_2)))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (ql1::int) (l1::(int list)) (l2::(int list)).
      ((ql1 ~= 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX l1_tail::(int list).
  \<lceil>(l1 = (x # l1_tail))\<rceil>\<^sub>p &&
  \<lceil>((x # l) = ((x # l1_tail) @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation dequeue_entail_wit_4_1 :: "bool" where
  "dequeue_entail_wit_4_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (rev_l2::(int list)) (ql1::int).
      (((x # l) = rev_l2) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> 0)
  ** (sll ql1 rev_l2)) |-- (  EX ql1_2::int. EX ql2::int. EX l1_tail::(int list). EX l2::(int list).
  \<lceil>((x # l) = ((x # l1_tail) @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1_2 (x # l1_tail))
  ** (sll ql2 l2)))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (rev_l2::(int list)).
      (((x # l) = rev_l2) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(rev_l2 = (rev_l2 @ (rev ([] :: int list) :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation dequeue_entail_wit_4_1_split_goal_1 :: "bool" where
  "dequeue_entail_wit_4_1_split_goal_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (rev_l2::(int list)).
      (((x # l) = rev_l2) \<longrightarrow>
      (rev_l2 = (rev_l2 @ (rev ([] :: int list) :: (int list))))))"

abbreviation dequeue_entail_wit_4_2 :: "bool" where
  "dequeue_entail_wit_4_2 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (ql1::int) (ql2::int) (l1_tail::(int list)) (l2::(int list)).
      ((ql1 ~= 0) \<longrightarrow>
      ((x # l) = ((x # l1_tail) @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 (x # l1_tail))
  ** (sll ql2 l2)) |-- (  EX ql1_2::int. EX ql2_2::int. EX l1_tail_2::(int list). EX l2_2::(int list).
  \<lceil>((x # l) = ((x # l1_tail_2) @ (rev l2_2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2_2)
  ** (sll ql1_2 (x # l1_tail_2))
  ** (sll ql2_2 l2_2)))))"

abbreviation dequeue_return_wit_1 :: "bool" where
  "dequeue_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (ql2::int) (l1_tail::(int list)) (l2::(int list)) (p_v::int).
      (((x # l) = ((x # l1_tail) @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> p_v)
  ** (sll p_v l1_tail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql2 l2)) |-- (  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (store_queue q l)))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (q::int) (ql2::int) (l1_tail::(int list)) (l2::(int list)) (p_v::int).
      (((x # l) = ((x # l1_tail) @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> p_v)
  ** (sll p_v l1_tail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql2 l2)) |-- (  (store_queue q l))))))"

abbreviation dequeue_return_wit_1_split_goal_spatial :: "bool" where
  "dequeue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (ql2::int) (l1_tail::(int list)) (l2::(int list)) (p_v::int).
      (((x # l) = ((x # l1_tail) @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> p_v)
  ** (sll p_v l1_tail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql2 l2)) |-- (  (store_queue q l)))))"

abbreviation dequeue_partial_solve_wit_1 :: "bool" where
  "dequeue_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (ql1::int) (ql2::int) (l1::(int list)) (l2::(int list)).
      ((ql1 = 0) \<longrightarrow>
      ((x # l) = (l1 @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)
  ** (sll ql2 l2)) |-- (  \<lceil>(ql1 = 0)\<rceil>\<^sub>p &&
  \<lceil>((x # l) = (l1 @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  (sll ql2 l2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 l1)))))"

abbreviation dequeue_partial_solve_wit_2 :: "bool" where
  "dequeue_partial_solve_wit_2 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (ql1::int) (ql2::int) (l1_tail::(int list)) (l2::(int list)).
      (((x # l) = ((x # l1_tail) @ (rev l2 :: (int list)))) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql1 (x # l1_tail))
  ** (sll ql2 l2)) |-- (  \<lceil>((x # l) = ((x # l1_tail) @ (rev l2 :: (int list))))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l1'') # PTR |-> ql1)
  ** (sll ql1 (x # l1_tail))
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''l2'') # PTR |-> ql2)
  ** (sll ql2 l2)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "rev", "store_queue", "sllbseg", "sllseg", "(#)", "[]", "sll"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + functional_queue_goal_Operations  + qcp_strategy_1: sll_strategy_goal.sll_Strategy_Correct  + qcp_strategy_2: functional_queue_strategy_goal.functional_queue_Strategy_Correct 
+
  assumes proof_of_push_return_wit_1: "push_return_wit_1"
  and proof_of_push_partial_solve_wit_1: "push_partial_solve_wit_1"
  and proof_of_pop_return_wit_1: "pop_return_wit_1"
  and proof_of_pop_partial_solve_wit_1: "pop_partial_solve_wit_1"
  and proof_of_pop_partial_solve_wit_2: "pop_partial_solve_wit_2"
  and proof_of_enqueue_entail_wit_1: "enqueue_entail_wit_1"
  and proof_of_enqueue_return_wit_1: "enqueue_return_wit_1"
  and proof_of_enqueue_partial_solve_wit_1: "enqueue_partial_solve_wit_1"
  and proof_of_dequeue_safety_wit_1: "dequeue_safety_wit_1"
  and proof_of_dequeue_safety_wit_2: "dequeue_safety_wit_2"
  and proof_of_dequeue_entail_wit_1: "dequeue_entail_wit_1"
  and proof_of_dequeue_entail_wit_2: "dequeue_entail_wit_2"
  and proof_of_dequeue_entail_wit_3: "dequeue_entail_wit_3"
  and proof_of_dequeue_entail_wit_4_1: "dequeue_entail_wit_4_1"
  and proof_of_dequeue_entail_wit_4_2: "dequeue_entail_wit_4_2"
  and proof_of_dequeue_return_wit_1: "dequeue_return_wit_1"
  and proof_of_dequeue_partial_solve_wit_1: "dequeue_partial_solve_wit_1"
  and proof_of_dequeue_partial_solve_wit_2: "dequeue_partial_solve_wit_2"

end
