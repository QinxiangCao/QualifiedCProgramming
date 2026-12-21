theory dll_queue_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_dll_queue.dll_queue_lib" "Strategy_dll_queue.dll_queue_strategy_goal" "dll_queue_c_program"
begin

named_theorems dll_queue_goal_vc_proofs "Primary VC proofs"

locale dll_queue_goal_Operations = QCP32BE_Operations  + CEnv dll_queue_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> dll_queue_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(dll_queue_def_h_program.StructPredqueue dll_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(dll_queue_def_h_program.UndefStructPredqueue dll_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "dll_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "dll_queue_def_h_program.zero_record_queue"), ("make_record_queue", "dll_queue_def_h_program.make_record_queue"), ("queue_head", "dll_queue_def_h_program.queue_head"), ("queue_tail", "dll_queue_def_h_program.queue_tail"), ("StructPredlist", "(dll_queue_def_h_program.StructPredlist dll_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(dll_queue_def_h_program.UndefStructPredlist dll_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "dll_queue_def_h_program.StructPaddinglist"), ("zero_record_list", "dll_queue_def_h_program.zero_record_list"), ("make_record_list", "dll_queue_def_h_program.make_record_list"), ("list_data", "dll_queue_def_h_program.list_data"), ("list_next", "dll_queue_def_h_program.list_next"), ("list_prev", "dll_queue_def_h_program.list_prev")]\<close>

abbreviation enqueue_safety_wit_1 :: "bool" where
  "enqueue_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_safety_wit_2 :: "bool" where
  "enqueue_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_safety_wit_3 :: "bool" where
  "enqueue_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_safety_wit_4 :: "bool" where
  "enqueue_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (l0::(int list)) (qtailv::int) (qtail::int) (qhead::int) (qtailnext::int) (qtailprev::int) (p::int).
      ((p ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (l0 @ (qtailv # ([] :: int list)))) \<longrightarrow>
      (qtailnext = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (dllseg qhead qtail (0::int) qtailprev l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtailprev)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> qtailv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_entail_wit_1 :: "bool" where
  "enqueue_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int.
  (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail))))) \<or>
(
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int.
  (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)))))"

abbreviation enqueue_entail_wit_2 :: "bool" where
  "enqueue_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead ~= 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  EX l0::(int list). EX qtailv::int. EX qtail_2::int. EX qhead_2::int. EX qtailnext::int. EX qtailprev::int.
  \<lceil>(retval ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qhead_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l = (l0 @ (qtailv # ([] :: int list))))\<rceil>\<^sub>p &&
  \<lceil>(qtailnext = 0)\<rceil>\<^sub>p
  &&  (dllseg qhead_2 qtail_2 (0::int) qtailprev l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qtailnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail_2) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtailprev)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> qtailv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)))))) \<or>
(
(\<forall> (l::(int list)) (qhead::int) (qtail::int) (retval::int).
      ((qhead ~= 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  (dllseg qhead (0::int) (0::int) qtail l)) |-- (  EX l0::(int list). EX qtailv::int. EX qtailprev::int.
  \<lceil>(retval ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l = (l0 @ (qtailv # ([] :: int list))))\<rceil>\<^sub>p
  &&  (dllseg qhead qtail (0::int) qtailprev l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtailprev)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> qtailv))))))"

abbreviation enqueue_return_wit_1 :: "bool" where
  "enqueue_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((x <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)) |-- (  (store_queue q (l @ (x # ([] :: int list)))))))))"

abbreviation enqueue_return_wit_1_split_goal_spatial :: "bool" where
  "enqueue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((x <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (retval) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> retval)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> retval)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))"

abbreviation enqueue_return_wit_2 :: "bool" where
  "enqueue_return_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (l0::(int list)) (qtailv::int) (qtail::int) (qhead::int) (qtailnext::int) (qtailprev::int) (p::int).
      ((p ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (l0 @ (qtailv # ([] :: int list)))) \<longrightarrow>
      (qtailnext = 0) \<longrightarrow>
      ((  (dllseg qhead qtail (0::int) qtailprev l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtailprev)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> qtailv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (x::int) (l0::(int list)) (qtailv::int) (qtail::int) (qhead::int) (qtailnext::int) (qtailprev::int) (p::int).
      ((x <= INT_MAX) \<longrightarrow>
      (qtailv <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (qtailv >= INT_MIN) \<longrightarrow>
      (p ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (l0 @ (qtailv # ([] :: int list)))) \<longrightarrow>
      (qtailnext = 0) \<longrightarrow>
      ((  (dllseg qhead qtail (0::int) qtailprev l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtailprev)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> qtailv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)) |-- (  (store_queue q (l @ (x # ([] :: int list)))))))))"

abbreviation enqueue_return_wit_2_split_goal_spatial :: "bool" where
  "enqueue_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (l0::(int list)) (qtailv::int) (qtail::int) (qhead::int) (qtailnext::int) (qtailprev::int) (p::int).
      ((x <= INT_MAX) \<longrightarrow>
      (qtailv <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (qtailv >= INT_MIN) \<longrightarrow>
      (p ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (l0 @ (qtailv # ([] :: int list)))) \<longrightarrow>
      (qtailnext = 0) \<longrightarrow>
      ((  (dllseg qhead qtail (0::int) qtailprev l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtailprev)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qtail) (COT_base (FET_struct ''list'')) ''data'') # INT |-> qtailv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qtail)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))"

abbreviation enqueue_partial_solve_wit_1 :: "bool" where
  "enqueue_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int).
      ((  (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  (dllseg qhead (0::int) (0::int) qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail))))"

abbreviation dequeue_safety_wit_1 :: "bool" where
  "dequeue_safety_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x0'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> qhead)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_safety_wit_2 :: "bool" where
  "dequeue_safety_wit_2 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x0'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> qhead)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_safety_wit_3 :: "bool" where
  "dequeue_safety_wit_3 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)) (p::int).
      ((qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** ((cenv_variable_address qcp_selected_env ''x0'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> p)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> headv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_entail_wit_1 :: "bool" where
  "dequeue_entail_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)))))"

abbreviation dequeue_entail_wit_2 :: "bool" where
  "dequeue_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  EX qhead_2::int. EX qtail_2::int. EX headv::int. EX qheadnext_2::int. EX l0::(int list).
  \<lceil>(qhead_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l = (headv # l0))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead_2) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead_2) (COT_base (FET_struct ''list'')) ''data'') # INT |-> headv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead_2) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext_2)
  ** (dllseg qheadnext_2 (0::int) qhead_2 qtail_2 l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead_2)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail_2)))))) \<or>
(
(\<forall> (l::(int list)) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)) |-- (  EX headv::int. EX qheadnext_2::int. EX l0::(int list).
  \<lceil>(qheadnext ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l = (headv # l0))\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qheadnext) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qheadnext) (COT_base (FET_struct ''list'')) ''data'') # INT |-> headv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qheadnext) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext_2)
  ** (dllseg qheadnext_2 (0::int) qheadnext qtail l0))))))"

abbreviation dequeue_return_wit_1 :: "bool" where
  "dequeue_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> 0)) |-- (  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (store_queue q l)))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> 0)) |-- (  (store_queue q l))))))"

abbreviation dequeue_return_wit_1_split_goal_spatial :: "bool" where
  "dequeue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> 0)) |-- (  (store_queue q l)))))"

abbreviation dequeue_return_wit_2 :: "bool" where
  "dequeue_return_wit_2 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)).
      ((qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> headv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (store_queue q l)))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)).
      ((headv <= INT_MAX) \<longrightarrow>
      (headv >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> headv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  (store_queue q l))))))"

abbreviation dequeue_return_wit_2_split_goal_spatial :: "bool" where
  "dequeue_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)).
      ((headv <= INT_MAX) \<longrightarrow>
      (headv >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> headv)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qhead)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  (store_queue q l)))))"

abbreviation dequeue_partial_solve_wit_1 :: "bool" where
  "dequeue_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''next'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''prev'') # PTR |-> 0)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (qhead) (COT_base (FET_struct ''list'')) ''data'') # INT |-> x)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''head'') # PTR |-> qheadnext)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''queue'')) ''tail'') # PTR |-> qtail)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "dllseg", "store_queue"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + dll_queue_goal_Operations  + qcp_strategy_1: dll_queue_strategy_goal.dll_queue_Strategy_Correct 
+
  assumes proof_of_enqueue_safety_wit_1: "enqueue_safety_wit_1"
  and proof_of_enqueue_safety_wit_2: "enqueue_safety_wit_2"
  and proof_of_enqueue_safety_wit_3: "enqueue_safety_wit_3"
  and proof_of_enqueue_safety_wit_4: "enqueue_safety_wit_4"
  and proof_of_enqueue_entail_wit_1: "enqueue_entail_wit_1"
  and proof_of_enqueue_entail_wit_2: "enqueue_entail_wit_2"
  and proof_of_enqueue_return_wit_1: "enqueue_return_wit_1"
  and proof_of_enqueue_return_wit_2: "enqueue_return_wit_2"
  and proof_of_enqueue_partial_solve_wit_1: "enqueue_partial_solve_wit_1"
  and proof_of_dequeue_safety_wit_1: "dequeue_safety_wit_1"
  and proof_of_dequeue_safety_wit_2: "dequeue_safety_wit_2"
  and proof_of_dequeue_safety_wit_3: "dequeue_safety_wit_3"
  and proof_of_dequeue_entail_wit_1: "dequeue_entail_wit_1"
  and proof_of_dequeue_entail_wit_2: "dequeue_entail_wit_2"
  and proof_of_dequeue_return_wit_1: "dequeue_return_wit_1"
  and proof_of_dequeue_return_wit_2: "dequeue_return_wit_2"
  and proof_of_dequeue_partial_solve_wit_1: "dequeue_partial_solve_wit_1"

end
