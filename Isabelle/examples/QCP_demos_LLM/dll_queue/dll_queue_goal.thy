theory dll_queue_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_dll_queue.dll_queue_lib" "Strategy_dll_queue.dll_queue_strategy_goal"
begin

named_theorems dll_queue_goal_vc_proofs "Primary VC proofs"

locale dll_queue_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation enqueue_safety_wit_1 :: "bool" where
  "enqueue_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(''p'') # PTR |-> retval)
  ** (&(''q'') # PTR |-> q)
  ** (&(''x'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_safety_wit_2 :: "bool" where
  "enqueue_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(''p'') # PTR |-> retval)
  ** (&(''q'') # PTR |-> q)
  ** (&(''x'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> retval)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_safety_wit_3 :: "bool" where
  "enqueue_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(''p'') # PTR |-> retval)
  ** (&(''q'') # PTR |-> q)
  ** (&(''x'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> retval)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_safety_wit_4 :: "bool" where
  "enqueue_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (l0::(int list)) (qtailv::int) (qtail::int) (qhead::int) (qtailnext::int) (qtailprev::int) (p::int).
      ((p ~= 0) \<longrightarrow>
      (qtail ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (l0 @ (qtailv # ([] :: int list)))) \<longrightarrow>
      (qtailnext = 0) \<longrightarrow>
      ((  (&(''x'') # INT |-> x)
  ** (&(''q'') # PTR |-> q)
  ** (&(''p'') # PTR |-> p)
  ** (dllseg qhead qtail (0::int) qtailprev l0)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> p)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> p)
  ** (&(qtail # ''list'' ->ₛ ''prev'') # PTR |-> qtailprev)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> qtailv)
  ** (&(p # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(p # ''list'' ->ₛ ''prev'') # PTR |-> qtail)
  ** (&(p # ''list'' ->ₛ ''data'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation enqueue_entail_wit_1 :: "bool" where
  "enqueue_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int.
  (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail))))) \<or>
(
(\<forall> (l::(int list)) (q::int).
      ((  (store_queue q l)) |-- (  EX qhead::int. EX qtail::int.
  (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)))))"

abbreviation enqueue_entail_wit_2 :: "bool" where
  "enqueue_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead ~= 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  EX l0::(int list). EX qtailv::int. EX qtail_2::int. EX qhead_2::int. EX qtailnext::int. EX qtailprev::int.
  \<lceil>(retval ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qtail_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(qhead_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l = (l0 @ (qtailv # ([] :: int list))))\<rceil>\<^sub>p &&
  \<lceil>(qtailnext = 0)\<rceil>\<^sub>p
  &&  (dllseg qhead_2 qtail_2 (0::int) qtailprev l0)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail_2)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead_2)
  ** (&(qtail_2 # ''list'' ->ₛ ''next'') # PTR |-> qtailnext)
  ** (&(qtail_2 # ''list'' ->ₛ ''prev'') # PTR |-> qtailprev)
  ** (&(qtail_2 # ''list'' ->ₛ ''data'') # INT |-> qtailv)
  ** (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)))))) \<or>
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
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(qtail # ''list'' ->ₛ ''prev'') # PTR |-> qtailprev)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> qtailv))))))"

abbreviation enqueue_return_wit_1 :: "bool" where
  "enqueue_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> retval)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((x <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> retval)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)) |-- (  (store_queue q (l @ (x # ([] :: int list)))))))))"

abbreviation enqueue_return_wit_1_split_goal_spatial :: "bool" where
  "enqueue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (x::int) (qhead::int) (qtail::int) (retval::int).
      ((x <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (qhead = 0) \<longrightarrow>
      (retval ~= 0) \<longrightarrow>
      ((  (&(retval # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(retval # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> retval)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> retval)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))"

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
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> p)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> p)
  ** (&(qtail # ''list'' ->ₛ ''prev'') # PTR |-> qtailprev)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> qtailv)
  ** (&(p # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(p # ''list'' ->ₛ ''prev'') # PTR |-> qtail)
  ** (&(p # ''list'' ->ₛ ''data'') # INT |-> x)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))) \<or>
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
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> p)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> p)
  ** (&(qtail # ''list'' ->ₛ ''prev'') # PTR |-> qtailprev)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> qtailv)
  ** (&(p # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(p # ''list'' ->ₛ ''prev'') # PTR |-> qtail)
  ** (&(p # ''list'' ->ₛ ''data'') # INT |-> x)) |-- (  (store_queue q (l @ (x # ([] :: int list)))))))))"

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
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> p)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(qtail # ''list'' ->ₛ ''next'') # PTR |-> p)
  ** (&(qtail # ''list'' ->ₛ ''prev'') # PTR |-> qtailprev)
  ** (&(qtail # ''list'' ->ₛ ''data'') # INT |-> qtailv)
  ** (&(p # ''list'' ->ₛ ''next'') # PTR |-> 0)
  ** (&(p # ''list'' ->ₛ ''prev'') # PTR |-> qtail)
  ** (&(p # ''list'' ->ₛ ''data'') # INT |-> x)) |-- (  (store_queue q (l @ (x # ([] :: int list))))))))"

abbreviation enqueue_partial_solve_wit_1 :: "bool" where
  "enqueue_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int).
      ((  (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  (dllseg qhead (0::int) (0::int) qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail))))"

abbreviation dequeue_safety_wit_1 :: "bool" where
  "dequeue_safety_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      ((  (&(''x0'') # INT |-> x)
  ** (&(''p'') # PTR |-> qhead)
  ** (&(''q'') # PTR |-> q)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_safety_wit_2 :: "bool" where
  "dequeue_safety_wit_2 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (&(''x0'') # INT |-> x)
  ** (&(''p'') # PTR |-> qhead)
  ** (&(''q'') # PTR |-> q)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_safety_wit_3 :: "bool" where
  "dequeue_safety_wit_3 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)) (p::int).
      ((qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  (&(''q'') # PTR |-> q)
  ** (&(''x0'') # INT |-> x)
  ** (&(''p'') # PTR |-> p)
  ** (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> p)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> headv)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation dequeue_entail_wit_1 :: "bool" where
  "dequeue_entail_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p
  &&  (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail))))) \<or>
(
(\<forall> (x::int) (l::(int list)) (q::int).
      ((  (store_queue q (x # l))) |-- (  EX qhead::int. EX qtail::int. EX qheadnext::int.
  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p
  &&  (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)))))"

abbreviation dequeue_entail_wit_2 :: "bool" where
  "dequeue_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  EX qhead_2::int. EX qtail_2::int. EX headv::int. EX qheadnext_2::int. EX l0::(int list).
  \<lceil>(qhead_2 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l = (headv # l0))\<rceil>\<^sub>p
  &&  (&(qhead_2 # ''list'' ->ₛ ''prev'') # PTR |-> qhead)
  ** (&(qhead_2 # ''list'' ->ₛ ''data'') # INT |-> headv)
  ** (&(qhead_2 # ''list'' ->ₛ ''next'') # PTR |-> qheadnext_2)
  ** (dllseg qheadnext_2 (0::int) qhead_2 qtail_2 l0)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead_2)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail_2)))))) \<or>
(
(\<forall> (l::(int list)) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext ~= 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)) |-- (  EX headv::int. EX qheadnext_2::int. EX l0::(int list).
  \<lceil>(qheadnext ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(l = (headv # l0))\<rceil>\<^sub>p
  &&  (&(qheadnext # ''list'' ->ₛ ''prev'') # PTR |-> qhead)
  ** (&(qheadnext # ''list'' ->ₛ ''data'') # INT |-> headv)
  ** (&(qheadnext # ''list'' ->ₛ ''next'') # PTR |-> qheadnext_2)
  ** (dllseg qheadnext_2 (0::int) qheadnext qtail l0))))))"

abbreviation dequeue_return_wit_1 :: "bool" where
  "dequeue_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> 0)) |-- (  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (store_queue q l)))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> 0)) |-- (  (store_queue q l))))))"

abbreviation dequeue_return_wit_1_split_goal_spatial :: "bool" where
  "dequeue_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qheadnext = 0) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      ((  (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> 0)) |-- (  (store_queue q l)))))"

abbreviation dequeue_return_wit_2 :: "bool" where
  "dequeue_return_wit_2 \<equiv>
    (
(\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)).
      ((qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> headv)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(x = x)\<rceil>\<^sub>p
  &&  (store_queue q l)))))) \<or>
(
(\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)).
      ((headv <= INT_MAX) \<longrightarrow>
      (headv >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> headv)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  (store_queue q l))))))"

abbreviation dequeue_return_wit_2_split_goal_spatial :: "bool" where
  "dequeue_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (q::int) (qhead::int) (qtail::int) (headv::int) (qheadnext::int) (l0::(int list)).
      ((headv <= INT_MAX) \<longrightarrow>
      (headv >= INT_MIN) \<longrightarrow>
      (qhead ~= 0) \<longrightarrow>
      (l = (headv # l0)) \<longrightarrow>
      ((  (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> headv)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l0)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qhead)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  (store_queue q l)))))"

abbreviation dequeue_partial_solve_wit_1 :: "bool" where
  "dequeue_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (l::(int list)) (q::int) (qhead::int) (qtail::int) (qheadnext::int).
      ((qhead ~= 0) \<longrightarrow>
      ((  (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)) |-- (  \<lceil>(qhead ~= 0)\<rceil>\<^sub>p
  &&  (&(qhead # ''list'' ->ₛ ''next'') # PTR |-> qheadnext)
  ** (&(qhead # ''list'' ->ₛ ''prev'') # PTR |-> 0)
  ** (&(qhead # ''list'' ->ₛ ''data'') # INT |-> x)
  ** (dllseg qheadnext (0::int) qhead qtail l)
  ** (&(q # ''queue'' ->ₛ ''head'') # PTR |-> qheadnext)
  ** (&(q # ''queue'' ->ₛ ''tail'') # PTR |-> qtail)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "dllseg", "store_queue"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + dll_queue_goal_Operations  + dll_queue_strategy_goal.dll_queue_Strategy_Correct 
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
