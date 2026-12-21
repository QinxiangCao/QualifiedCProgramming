theory sll_queue_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_sll.sll_lib" "Strategy_sll_queue.sll_queue_lib" "Strategy_sll.sll_strategy_goal" "Strategy_sll_queue.sll_queue_strategy_goal" "sll_queue_c_program"
begin

named_theorems sll_queue_goal_vc_proofs "Primary VC proofs"

locale sll_queue_goal_Operations = QCP32BE_Operations  + CEnv sll_queue_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> sll_queue_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(sll_queue_def_h_program.StructPredqueue sll_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(sll_queue_def_h_program.UndefStructPredqueue sll_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "sll_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "sll_queue_def_h_program.zero_record_queue"), ("make_record_queue", "sll_queue_def_h_program.make_record_queue"), ("queue_head", "sll_queue_def_h_program.queue_head"), ("queue_tail", "sll_queue_def_h_program.queue_tail"), ("StructPredlist", "(sll_def_h_program.StructPredlist sll_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist sll_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

abbreviation enqueue_entail_wit_1 :: "bool" where
  "enqueue_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int.
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l))))) \<or>
(
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int.
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l)))))"

abbreviation enqueue_return_wit_1 :: "bool" where
  "enqueue_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int) (retval_next::int) (retval_data::int).
      ((retval ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval_next)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> retval_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval)
  ** (sllseg qhead qtail l)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int) (retval_next::int) (retval_data::int).
      ((x <= INT_MAX) \<longrightarrow>
      (retval_data <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (retval_data >= INT_MIN) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval_next)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> retval_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval)
  ** (sllseg qhead qtail l)) |-- (  (store_queue q (l @ (x # ([] :: int list)))))))))"

abbreviation enqueue_return_wit_1_split_goal_spatial :: "bool" where
  "enqueue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int) (retval_next::int) (retval_data::int).
      ((x <= INT_MAX) \<longrightarrow>
      (retval_data <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (retval_data >= INT_MIN) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval_next)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> retval_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval)
  ** (sllseg qhead qtail l)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))"

abbreviation enqueue_partial_solve_wit_1 :: "bool" where
  "enqueue_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int).
      ((qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l)) |-- (  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l)))))"

abbreviation dequeue_entail_wit_1 :: "bool" where
  "dequeue_entail_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)))))"

abbreviation dequeue_return_wit_1 :: "bool" where
  "dequeue_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (store_queue q l)))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((u <= INT_MAX) \<longrightarrow>
      (u >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  (store_queue q l))))))"

abbreviation dequeue_return_wit_1_split_goal_spatial :: "bool" where
  "dequeue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((u <= INT_MAX) \<longrightarrow>
      (u >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  (store_queue q l)))))"

abbreviation dequeue_partial_solve_wit_1 :: "bool" where
  "dequeue_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> u)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)))))"

abbreviation init_empty_queue_return_wit_1 :: "bool" where
  "init_empty_queue_return_wit_1 \<equiv>
    (
(\<forall> (retval::int) (retval_head::int) (retval_tail::int) (retval_2::int) (retval_next::int) (retval_data::int).
      ((retval_2 ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (retval_head = 0) \<longrightarrow>
      (retval_tail = 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval_next)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> retval_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval_2)) |-- (  (store_queue retval ([] :: int list))))))) \<or>
(
(\<forall> (retval::int) (retval_head::int) (retval_tail::int) (retval_2::int) (retval_next::int) (retval_data::int).
      ((retval_data <= INT_MAX) \<longrightarrow>
      (retval_data >= INT_MIN) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (retval_head = 0) \<longrightarrow>
      (retval_tail = 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval_next)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> retval_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval_2)) |-- (  (store_queue retval ([] :: int list)))))))"

abbreviation init_empty_queue_return_wit_1_split_goal_spatial :: "bool" where
  "init_empty_queue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (retval::int) (retval_head::int) (retval_tail::int) (retval_2::int) (retval_next::int) (retval_data::int).
      ((retval_data <= INT_MAX) \<longrightarrow>
      (retval_data >= INT_MIN) \<longrightarrow>
      (retval_2 ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      (retval_head = 0) \<longrightarrow>
      (retval_tail = 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> retval_next)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> retval_data)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval_2)) |-- (  (store_queue retval ([] :: int list))))))"

abbreviation init_empty_queue_partial_solve_wit_1 :: "bool" where
  "init_empty_queue_partial_solve_wit_1 \<equiv>
    ((  TT && emp ) |-- (  TT && emp ))"

abbreviation init_empty_queue_partial_solve_wit_2 :: "bool" where
  "init_empty_queue_partial_solve_wit_2 \<equiv>
    (\<forall> (retval::int) (retval_head::int) (retval_tail::int).
      ((retval ~= 0) \<longrightarrow>
      (retval_head = 0) \<longrightarrow>
      (retval_tail = 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval_head)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval_tail)) |-- (  \<lceil>(retval ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(retval_head = 0)\<rceil>\<^sub>p &&
  \<lceil>(retval_tail = 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval_head)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval_tail)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "store_queue", "sllbseg", "sllseg", "(#)", "[]", "sll"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + sll_queue_goal_Operations  + qcp_strategy_1: sll_strategy_goal.sll_Strategy_Correct  + qcp_strategy_2: sll_queue_strategy_goal.sll_queue_Strategy_Correct 
+
  assumes proof_of_enqueue_entail_wit_1: "enqueue_entail_wit_1"
  and proof_of_enqueue_return_wit_1: "enqueue_return_wit_1"
  and proof_of_enqueue_partial_solve_wit_1: "enqueue_partial_solve_wit_1"
  and proof_of_dequeue_entail_wit_1: "dequeue_entail_wit_1"
  and proof_of_dequeue_return_wit_1: "dequeue_return_wit_1"
  and proof_of_dequeue_partial_solve_wit_1: "dequeue_partial_solve_wit_1"
  and proof_of_init_empty_queue_return_wit_1: "init_empty_queue_return_wit_1"
  and proof_of_init_empty_queue_partial_solve_wit_1: "init_empty_queue_partial_solve_wit_1"
  and proof_of_init_empty_queue_partial_solve_wit_2: "init_empty_queue_partial_solve_wit_2"

end
