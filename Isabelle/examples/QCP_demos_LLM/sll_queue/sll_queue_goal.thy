theory sll_queue_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_sll.sll_lib" "Strategy_sll_queue.sll_queue_lib" "Strategy_sll.sll_strategy_goal" "Strategy_sll_queue.sll_queue_strategy_goal"
begin

named_theorems sll_queue_goal_vc_proofs "Primary VC proofs"

locale sll_queue_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation enqueue_entail_wit_1 :: "bool" where
  "enqueue_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int.
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l))))) \<or>
(
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int.
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l)))))"

abbreviation enqueue_return_wit_1 :: "bool" where
  "enqueue_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int) (retval_next::int) (retval_data::int).
      ((retval ~= 0) \<longrightarrow>
      (retval_next = 0) \<longrightarrow>
      (retval_data = 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> retval_next)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> retval_data)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> retval)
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
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> retval_next)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> retval_data)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> retval)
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
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> retval_next)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> retval_data)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> retval)
  ** (sllseg qhead qtail l)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))"

abbreviation enqueue_partial_solve_wit_1 :: "bool" where
  "enqueue_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int).
      ((qtail ~= 0) \<longrightarrow>
      ((  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l)) |-- (  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qhead qtail l)))))"

abbreviation dequeue_entail_wit_1 :: "bool" where
  "dequeue_entail_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX u::int. EX v::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)))))"

abbreviation dequeue_return_wit_1 :: "bool" where
  "dequeue_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (store_queue q l)))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((u <= INT_MAX) \<longrightarrow>
      (u >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  (store_queue q l))))))"

abbreviation dequeue_return_wit_1_split_goal_spatial :: "bool" where
  "dequeue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((u <= INT_MAX) \<longrightarrow>
      (u >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  (store_queue q l)))))"

abbreviation dequeue_partial_solve_wit_1 :: "bool" where
  "dequeue_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (u::int) (v::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      ((  (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
  ** (sllseg qheadnext qtail l)) |-- (  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail ~= 0)\<rceil>\<^sub>p
  &&  (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> u)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> v)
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
      ((  (&(retval_2 # ''list'' ->ₛ ''next'') # PTR |-> retval_next)
  ** (&(retval_2 # ''list'' ->ₛ ''data'') # INT |-> retval_data)
  ** (&(retval # ''queue'' ->ₛ ''head'') # PTR |-> retval_2)
  ** (&(retval # ''queue'' ->ₛ ''tail'') # PTR |-> retval_2)) |-- (  (store_queue retval ([] :: int list))))))) \<or>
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
      ((  (&(retval_2 # ''list'' ->ₛ ''next'') # PTR |-> retval_next)
  ** (&(retval_2 # ''list'' ->ₛ ''data'') # INT |-> retval_data)
  ** (&(retval # ''queue'' ->ₛ ''head'') # PTR |-> retval_2)
  ** (&(retval # ''queue'' ->ₛ ''tail'') # PTR |-> retval_2)) |-- (  (store_queue retval ([] :: int list)))))))"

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
      ((  (&(retval_2 # ''list'' ->ₛ ''next'') # PTR |-> retval_next)
  ** (&(retval_2 # ''list'' ->ₛ ''data'') # INT |-> retval_data)
  ** (&(retval # ''queue'' ->ₛ ''head'') # PTR |-> retval_2)
  ** (&(retval # ''queue'' ->ₛ ''tail'') # PTR |-> retval_2)) |-- (  (store_queue retval ([] :: int list))))))"

abbreviation init_empty_queue_partial_solve_wit_1 :: "bool" where
  "init_empty_queue_partial_solve_wit_1 \<equiv>
    ((  TT && emp ) |-- (  TT && emp ))"

abbreviation init_empty_queue_partial_solve_wit_2 :: "bool" where
  "init_empty_queue_partial_solve_wit_2 \<equiv>
    (\<forall> (retval::int) (retval_head::int) (retval_tail::int).
      ((retval ~= 0) \<longrightarrow>
      (retval_head = 0) \<longrightarrow>
      (retval_tail = 0) \<longrightarrow>
      ((  (&(retval # ''queue'' ->ₛ ''head'') # PTR |-> retval_head)
  ** (&(retval # ''queue'' ->ₛ ''tail'') # PTR |-> retval_tail)) |-- (  \<lceil>(retval ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(retval_head = 0)\<rceil>\<^sub>p &&
  \<lceil>(retval_tail = 0)\<rceil>\<^sub>p
  &&  (&(retval # ''queue'' ->ₛ ''head'') # PTR |-> retval_head)
  ** (&(retval # ''queue'' ->ₛ ''tail'') # PTR |-> retval_tail)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "store_queue", "sllbseg", "sllseg", "(#)", "[]", "sll"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + sll_queue_goal_Operations  + sll_strategy_goal.sll_Strategy_Correct  + sll_queue_strategy_goal.sll_queue_Strategy_Correct 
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
