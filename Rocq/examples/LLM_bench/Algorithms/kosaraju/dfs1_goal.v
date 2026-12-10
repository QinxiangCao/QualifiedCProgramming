From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.

Module Specs.
Module dfs1.
Definition low_level_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (timer_v: Z),
ALL (X: (unit -> (KSt -> Prop))),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) =>
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)))
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) (_ : unit) =>
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (0 <= timer_v_) ”
  &&  “ (timer_v_ <= (count_nonzero (vis1_l_))) ”
  &&  “ (timer_v <= timer_v_) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_ ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
  F.
Definition bind_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (g: AdjGraph),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (timer_v: Z),
ALL (X: (B -> (KSt -> Prop))),
ALL (f: (unit -> (@ MonadErr.M  KSt B))),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) =>
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt B) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit B) ((dfs_finish (g) (u))) (f)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)))
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) (_ : unit) =>
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt B) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt B)) (f) (tt)) X ) ”
  &&  “ (0 <= timer_v_) ”
  &&  “ (timer_v_ <= (count_nonzero (vis1_l_))) ”
  &&  “ (timer_v <= timer_v_) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_ ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (timer_v: Z),
ALL (X: (unit -> (KSt -> Prop))),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) =>
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)))
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) (_ : unit) =>
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
  F.
End dfs1.
End Specs.

Module FnPtrSpec.
Module dfs1.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs1" ) ) Specs.dfs1.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs1" ) ) Specs.dfs1.bind_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs1" ) ) Specs.dfs1.high_level_spec.
End dfs1.
End FnPtrSpec.

(*----- Function dfs1 -----*)

Definition dfs1_safety_wit_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs1_safety_wit_2 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u radj_row_l 0))
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (1) (vis1_l)) )
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition dfs1_safety_wit_3 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u radj_row_l 0))
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (1) (vis1_l)) )
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs1_safety_wit_4 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH5 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH6 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH7 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH8 : (lo = (csr_lo (u) (radj_row_l)))) (PreH9 : (hi = (csr_hi (u) (radj_row_l)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= i)) (PreH12 : (i < hi)) (PreH13 : (hi <= (m_of (radj_row_l)))) (PreH14 : (0 <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : (0 <= timer_m)) (PreH18 : (timer_m <= (count_nonzero (vis1_m)))) (PreH19 : (timer_m < n)) (PreH20 : (timer_v <= timer_m)) (PreH21 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH22 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH23 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH24 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH25 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH26 : (0 <= v)) (PreH27 : (v < n)) (PreH28 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs1_safety_wit_5 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition dfs1_safety_wit_6 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs1_safety_wit_7 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis1_m 0) <> 0)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH27 : (0 <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition dfs1_safety_wit_8 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis1_m 0) <> 0)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH27 : (0 <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs1_safety_wit_9 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (IntArray.full fin n ((@replace_Znth Z) (timer_m) (u) (fin_m)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ ((timer_m + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (timer_m + 1 )) ”
.

Definition dfs1_safety_wit_10 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (IntArray.full fin n ((@replace_Znth Z) (timer_m) (u) (fin_m)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs1_entail_wit_1 :=
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (1) (vis1_l)) )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
|--
  EX (vis1_m: (@list Z))  (fin_m: (@list Z))  (timer_m: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((Znth u radj_row_l 0))) X ) ”
  &&  “ ((Znth u radj_row_l 0) = (csr_lo (u) (radj_row_l))) ”
  &&  “ ((Znth (u + 1 ) radj_row_l 0) = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= (Znth u radj_row_l 0)) ”
  &&  “ ((Znth u radj_row_l 0) <= (Znth u radj_row_l 0)) ”
  &&  “ ((Znth u radj_row_l 0) <= (Znth (u + 1 ) radj_row_l 0)) ”
  &&  “ ((Znth (u + 1 ) radj_row_l 0) <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m) ”
  &&  “ (timer_m <= (count_nonzero (vis1_m))) ”
  &&  “ (timer_m < n) ”
  &&  “ (timer_v <= timer_m) ”
  &&  “ ((timer_m + 1 ) <= (count_nonzero (vis1_m))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m ) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
) \/
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  TT && emp 
|--
  “ (dfs1_active_timer_surplus vis1_l ((@replace_Znth Z) (u) (1) (vis1_l)) timer_v timer_v ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) (1) (vis1_l))) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (u) (((@replace_Znth Z) (u) (1) (vis1_l))) (0)) <> 0) ”
  &&  “ ((timer_v + 1 ) <= (count_nonzero (((@replace_Znth Z) (u) (1) (vis1_l))))) ”
  &&  “ (timer_v <= (count_nonzero (((@replace_Znth Z) (u) (1) (vis1_l))))) ”
  &&  “ ((Znth (u + 1 ) radj_row_l 0) <= (m_of (radj_row_l))) ”
  &&  “ ((Znth u radj_row_l 0) <= (Znth (u + 1 ) radj_row_l 0)) ”
  &&  “ (0 <= (Znth u radj_row_l 0)) ”
  &&  “ ((Znth (u + 1 ) radj_row_l 0) = (csr_hi (u) (radj_row_l))) ”
  &&  “ ((Znth u radj_row_l 0) = (csr_lo (u) (radj_row_l))) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (((@replace_Znth Z) (u) (1) (vis1_l))) (fin_l) (timer_v)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((Znth u radj_row_l 0))) X ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v ((@replace_Znth Z) (u) (1) (vis1_l)) fin_l timer_v u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l ((@replace_Znth Z) (u) (1) (vis1_l)) timer_v n ) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l ((@replace_Znth Z) (u) (1) (vis1_l)) fin_l timer_v ) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l ((@replace_Znth Z) (u) (1) (vis1_l)) fin_l ) ”
  &&  emp
).

Definition dfs1_entail_wit_1_split_goal_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (dfs1_active_timer_surplus vis1_l ((@replace_Znth Z) (u) (1) (vis1_l)) timer_v timer_v )
.

Definition dfs1_entail_wit_1_split_goal_2 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) (1) (vis1_l))) (0)) <> 0))
.

Definition dfs1_entail_wit_1_split_goal_3 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (((@Znth Z) (u) (((@replace_Znth Z) (u) (1) (vis1_l))) (0)) <> 0)
.

Definition dfs1_entail_wit_1_split_goal_4 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((timer_v + 1 ) <= (count_nonzero (((@replace_Znth Z) (u) (1) (vis1_l)))))
.

Definition dfs1_entail_wit_1_split_goal_5 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (timer_v <= (count_nonzero (((@replace_Znth Z) (u) (1) (vis1_l)))))
.

Definition dfs1_entail_wit_1_split_goal_6 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((Znth (u + 1 ) radj_row_l 0) <= (m_of (radj_row_l)))
.

Definition dfs1_entail_wit_1_split_goal_7 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((Znth u radj_row_l 0) <= (Znth (u + 1 ) radj_row_l 0))
.

Definition dfs1_entail_wit_1_split_goal_8 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (0 <= (Znth u radj_row_l 0))
.

Definition dfs1_entail_wit_1_split_goal_9 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((Znth (u + 1 ) radj_row_l 0) = (csr_hi (u) (radj_row_l)))
.

Definition dfs1_entail_wit_1_split_goal_10 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((Znth u radj_row_l 0) = (csr_lo (u) (radj_row_l)))
.

Definition dfs1_entail_wit_1_split_goal_11 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (((@replace_Znth Z) (u) (1) (vis1_l))) (fin_l) (timer_v)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((Znth u radj_row_l 0))) X )
.

Definition dfs1_entail_wit_1_split_goal_12 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (dfs1_active_sequence_extension g vis1_l fin_l timer_v ((@replace_Znth Z) (u) (1) (vis1_l)) fin_l timer_v u )
.

Definition dfs1_entail_wit_1_split_goal_13 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (dfs1_finish_prefix_marked fin_l ((@replace_Znth Z) (u) (1) (vis1_l)) timer_v n )
.

Definition dfs1_entail_wit_1_split_goal_14 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (dfs1_sequence_state_ready g radj_col_l radj_row_l ((@replace_Znth Z) (u) (1) (vis1_l)) fin_l timer_v )
.

Definition dfs1_entail_wit_1_split_goal_15 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (csr_wf1 g radj_col_l radj_row_l ((@replace_Znth Z) (u) (1) (vis1_l)) fin_l )
.

Definition dfs1_entail_wit_2 :=
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X ) ”
  &&  “ (lo = (csr_lo (u) (radj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i < hi) ”
  &&  “ (hi <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m) ”
  &&  “ (timer_m <= (count_nonzero (vis1_m))) ”
  &&  “ (timer_m < n) ”
  &&  “ (timer_v <= timer_m) ”
  &&  “ ((timer_m + 1 ) <= (count_nonzero (vis1_m))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m ) ”
  &&  “ (0 <= (Znth i radj_col_l 0)) ”
  &&  “ ((Znth i radj_col_l 0) < n) ”
  &&  “ ((Znth i radj_col_l 0) = ((@Znth Z) (i) (radj_col_l) (0))) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
) \/
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  TT && emp 
|--
  “ ((Znth i radj_col_l 0) < n) ”
  &&  “ (0 <= (Znth i radj_col_l 0)) ”
  &&  emp
).

Definition dfs1_entail_wit_2_split_goal_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  ((Znth i radj_col_l 0) < n)
.

Definition dfs1_entail_wit_2_split_goal_2 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (0 <= (Znth i radj_col_l 0))
.

Definition dfs1_entail_wit_3_1 :=
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)
|--
  EX (vis1_m_2: (@list Z))  (fin_m_2: (@list Z))  (timer_m_2: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m_2 fin_m_2 ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_2 fin_m_2 timer_m_2 ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer_m_2 n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m_2 fin_m_2 timer_m_2 u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_2) (fin_m_2) (timer_m_2)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))) X ) ”
  &&  “ (lo = (csr_lo (u) (radj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= hi) ”
  &&  “ (hi <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m_2) ”
  &&  “ (timer_m_2 <= (count_nonzero (vis1_m_2))) ”
  &&  “ (timer_m_2 < n) ”
  &&  “ (timer_v <= timer_m_2) ”
  &&  “ ((timer_m_2 + 1 ) <= (count_nonzero (vis1_m_2))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m_2) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m_2) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m_2 timer_v timer_m_2 ) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  ((timer_p) # Int  |-> timer_m_2)
) \/
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  TT && emp 
|--
  “ (dfs1_active_timer_surplus vis1_l vis1_l_ timer_v timer_v_ ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (u) (vis1_l_) (0)) <> 0) ”
  &&  “ ((timer_v_ + 1 ) <= (count_nonzero (vis1_l_))) ”
  &&  “ (timer_v_ < n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))) X ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  emp
).

Definition dfs1_entail_wit_3_1_split_goal_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (dfs1_active_timer_surplus vis1_l vis1_l_ timer_v timer_v_ )
.

Definition dfs1_entail_wit_3_1_split_goal_2 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))
.

Definition dfs1_entail_wit_3_1_split_goal_3 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (((@Znth Z) (u) (vis1_l_) (0)) <> 0)
.

Definition dfs1_entail_wit_3_1_split_goal_4 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  ((timer_v_ + 1 ) <= (count_nonzero (vis1_l_)))
.

Definition dfs1_entail_wit_3_1_split_goal_5 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (timer_v_ < n)
.

Definition dfs1_entail_wit_3_1_split_goal_6 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))) X )
.

Definition dfs1_entail_wit_3_1_split_goal_7 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer_m vis1_l_ fin_l_ timer_v_ v )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 )))) (tt)) X )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer_m <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer_m timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : ((Znth v vis1_m 0) = 0)) (PreH13 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH14 : (csr1_faithful g radj_col_l radj_row_l )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH17 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH18 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH19 : (lo = (csr_lo (u) (radj_row_l)))) (PreH20 : (hi = (csr_hi (u) (radj_row_l)))) (PreH21 : (0 <= lo)) (PreH22 : (lo <= i)) (PreH23 : (i < hi)) (PreH24 : (hi <= (m_of (radj_row_l)))) (PreH25 : (0 <= u)) (PreH26 : (u < n)) (PreH27 : (n <= 2147483646)) (PreH28 : (0 <= timer_m)) (PreH29 : (timer_m <= (count_nonzero (vis1_m)))) (PreH30 : (timer_m < n)) (PreH31 : (timer_v <= timer_m)) (PreH32 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH33 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH34 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH35 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH36 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH37 : (0 <= v)) (PreH38 : (v < n)) (PreH39 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u )
.

Definition dfs1_entail_wit_3_2 :=
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis1_m 0) <> 0)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH27 : (0 <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  EX (vis1_m_2: (@list Z))  (fin_m_2: (@list Z))  (timer_m_2: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m_2 fin_m_2 ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_2 fin_m_2 timer_m_2 ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer_m_2 n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m_2 fin_m_2 timer_m_2 u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_2) (fin_m_2) (timer_m_2)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))) X ) ”
  &&  “ (lo = (csr_lo (u) (radj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= hi) ”
  &&  “ (hi <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m_2) ”
  &&  “ (timer_m_2 <= (count_nonzero (vis1_m_2))) ”
  &&  “ (timer_m_2 < n) ”
  &&  “ (timer_v <= timer_m_2) ”
  &&  “ ((timer_m_2 + 1 ) <= (count_nonzero (vis1_m_2))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m_2) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m_2) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m_2 timer_v timer_m_2 ) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  ((timer_p) # Int  |-> timer_m_2)
) \/
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis1_m 0) <> 0)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH27 : (0 <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  TT && emp 
|--
  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))) X ) ”
  &&  emp
).

Definition dfs1_entail_wit_3_2_split_goal_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis1_m 0) <> 0)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH27 : (0 <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))) X )
.

Definition dfs1_return_wit_1 :=
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (IntArray.full fin n ((@replace_Znth Z) (timer_m) (u) (fin_m)) )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  ((timer_p) # Int  |-> (timer_m + 1 ))
|--
  EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (0 <= timer_v_) ”
  &&  “ (timer_v_ <= (count_nonzero (vis1_l_))) ”
  &&  “ (timer_v <= timer_v_) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_ ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)
) \/
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  TT && emp 
|--
  “ (dfs1_timer_surplus_preserved vis1_l vis1_m timer_v (timer_m + 1 ) ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (((@replace_Znth Z) (timer_m) (u) (fin_m))) ((timer_m + 1 ))) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (dfs1_finish_prefix_marked ((@replace_Znth Z) (timer_m) (u) (fin_m)) vis1_m (timer_m + 1 ) n ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_m ((@replace_Znth Z) (timer_m) (u) (fin_m)) (timer_m + 1 ) u ) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m ((@replace_Znth Z) (timer_m) (u) (fin_m)) (timer_m + 1 ) ) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l vis1_m ((@replace_Znth Z) (timer_m) (u) (fin_m)) ) ”
  &&  emp
).

Definition dfs1_return_wit_1_split_goal_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (dfs1_timer_surplus_preserved vis1_l vis1_m timer_v (timer_m + 1 ) )
.

Definition dfs1_return_wit_1_split_goal_2 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (((@replace_Znth Z) (timer_m) (u) (fin_m))) ((timer_m + 1 ))) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X )
.

Definition dfs1_return_wit_1_split_goal_3 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (dfs1_finish_prefix_marked ((@replace_Znth Z) (timer_m) (u) (fin_m)) vis1_m (timer_m + 1 ) n )
.

Definition dfs1_return_wit_1_split_goal_4 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_m ((@replace_Znth Z) (timer_m) (u) (fin_m)) (timer_m + 1 ) u )
.

Definition dfs1_return_wit_1_split_goal_5 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m ((@replace_Znth Z) (timer_m) (u) (fin_m)) (timer_m + 1 ) )
.

Definition dfs1_return_wit_1_split_goal_6 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (csr_wf1 g radj_col_l radj_row_l vis1_m ((@replace_Znth Z) (timer_m) (u) (fin_m)) )
.

Definition dfs1_partial_solve_wit_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (((vis1 + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i vis1 u 0 n vis1_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
.

Definition dfs1_partial_solve_wit_2 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (IntArray.full vis1 n ((@replace_Znth Z) (u) (1) (vis1_l)) )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (((radj_row + (u * sizeof(INT)))) # Int  |-> (Znth u radj_row_l 0))
  **  (IntArray.missing_i radj_row u 0 (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (1) (vis1_l)) )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
.

Definition dfs1_partial_solve_wit_3 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v )) (PreH5 : (dfs1_finish_prefix_marked fin_l vis1_l timer_v n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X )) (PreH7 : (0 <= u)) (PreH8 : (u < n)) (PreH9 : (n <= 2147483646)) (PreH10 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH11 : (0 <= timer_v)) (PreH12 : (timer_v <= (count_nonzero (vis1_l)))) (PreH13 : (timer_v < n)),
  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (1) (vis1_l)) )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (((radj_row + ((u + 1 ) * sizeof(INT)))) # Int  |-> (Znth (u + 1 ) radj_row_l 0))
  **  (IntArray.missing_i radj_row (u + 1 ) 0 (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (1) (vis1_l)) )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)
.

Definition dfs1_partial_solve_wit_4 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (i < hi) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X ) ”
  &&  “ (lo = (csr_lo (u) (radj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= hi) ”
  &&  “ (hi <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m) ”
  &&  “ (timer_m <= (count_nonzero (vis1_m))) ”
  &&  “ (timer_m < n) ”
  &&  “ (timer_v <= timer_m) ”
  &&  “ ((timer_m + 1 ) <= (count_nonzero (vis1_m))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m ) ”
  &&  (((radj_col + (i * sizeof(INT)))) # Int  |-> (Znth i radj_col_l 0))
  **  (IntArray.missing_i radj_col i 0 (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
.

Definition dfs1_partial_solve_wit_5 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH2 : (csr1_faithful g radj_col_l radj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH5 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH6 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH7 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH8 : (lo = (csr_lo (u) (radj_row_l)))) (PreH9 : (hi = (csr_hi (u) (radj_row_l)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= i)) (PreH12 : (i < hi)) (PreH13 : (hi <= (m_of (radj_row_l)))) (PreH14 : (0 <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : (0 <= timer_m)) (PreH18 : (timer_m <= (count_nonzero (vis1_m)))) (PreH19 : (timer_m < n)) (PreH20 : (timer_v <= timer_m)) (PreH21 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH22 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH23 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH24 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH25 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH26 : (0 <= v)) (PreH27 : (v < n)) (PreH28 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X ) ”
  &&  “ (lo = (csr_lo (u) (radj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i < hi) ”
  &&  “ (hi <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m) ”
  &&  “ (timer_m <= (count_nonzero (vis1_m))) ”
  &&  “ (timer_m < n) ”
  &&  “ (timer_v <= timer_m) ”
  &&  “ ((timer_m + 1 ) <= (count_nonzero (vis1_m))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m ) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (i) (radj_col_l) (0))) ”
  &&  (((vis1 + (v * sizeof(INT)))) # Int  |-> (Znth v vis1_m 0))
  **  (IntArray.missing_i vis1 v 0 n vis1_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
.

Definition dfs1_partial_solve_wit_6_pure :=
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis1_m 0) = 0)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH27 : (0 <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))))) X ) ”
) \/
(
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (timer_m <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (u <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (timer_m >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (u >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth v vis1_m 0) = 0)) (PreH16 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH17 : (csr1_faithful g radj_col_l radj_row_l )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH21 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH22 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH23 : (lo = (csr_lo (u) (radj_row_l)))) (PreH24 : (hi = (csr_hi (u) (radj_row_l)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= i)) (PreH27 : (i < hi)) (PreH28 : (hi <= (m_of (radj_row_l)))) (PreH29 : (0 <= u)) (PreH30 : (u < n)) (PreH31 : (n <= 2147483646)) (PreH32 : (0 <= timer_m)) (PreH33 : (timer_m <= (count_nonzero (vis1_m)))) (PreH34 : (timer_m < n)) (PreH35 : (timer_v <= timer_m)) (PreH36 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH37 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH38 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH39 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH40 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH41 : (0 <= v)) (PreH42 : (v < n)) (PreH43 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))))) X ) ”
).

Definition dfs1_partial_solve_wit_6_pure_split_goal_1 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (timer_m <= INT_MAX)) (PreH2 : (v <= INT_MAX)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (u <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (timer_m >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (hi >= INT_MIN)) (PreH11 : (lo >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (u >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : ((Znth v vis1_m 0) = 0)) (PreH16 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH17 : (csr1_faithful g radj_col_l radj_row_l )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH21 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH22 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH23 : (lo = (csr_lo (u) (radj_row_l)))) (PreH24 : (hi = (csr_hi (u) (radj_row_l)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= i)) (PreH27 : (i < hi)) (PreH28 : (hi <= (m_of (radj_row_l)))) (PreH29 : (0 <= u)) (PreH30 : (u < n)) (PreH31 : (n <= 2147483646)) (PreH32 : (0 <= timer_m)) (PreH33 : (timer_m <= (count_nonzero (vis1_m)))) (PreH34 : (timer_m < n)) (PreH35 : (timer_v <= timer_m)) (PreH36 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH37 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH38 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH39 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH40 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH41 : (0 <= v)) (PreH42 : (v < n)) (PreH43 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "timer_p" ) )) # Ptr  |-> timer_p)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))))) X ) ”
.

Definition dfs1_partial_solve_wit_6_aux :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis1_m 0) = 0)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i < hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )) (PreH27 : (0 <= v)) (PreH28 : (v < n)) (PreH29 : (v = ((@Znth Z) (i) (radj_col_l) (0)))),
  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (v))) ((dfs_finish_fromK (g) (radj_col_l) (radj_row_l) (u) ((i + 1 ))))) X ) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (v) (vis1_m) (0)) = 0) ”
  &&  “ (0 <= timer_m) ”
  &&  “ (timer_m <= (count_nonzero (vis1_m))) ”
  &&  “ (timer_m < n) ”
  &&  “ ((Znth v vis1_m 0) = 0) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X ) ”
  &&  “ (lo = (csr_lo (u) (radj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i < hi) ”
  &&  “ (hi <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m) ”
  &&  “ (timer_m <= (count_nonzero (vis1_m))) ”
  &&  “ (timer_m < n) ”
  &&  “ (timer_v <= timer_m) ”
  &&  “ ((timer_m + 1 ) <= (count_nonzero (vis1_m))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m ) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (i) (radj_col_l) (0))) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
.

Definition dfs1_partial_solve_wit_6 := dfs1_partial_solve_wit_6_pure -> dfs1_partial_solve_wit_6_aux.

Definition dfs1_partial_solve_wit_7 :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) (vis1_m: (@list Z)) (fin_m: (@list Z)) (timer_m: Z) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH3 : (csr1_faithful g radj_col_l radj_row_l )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m )) (PreH6 : (dfs1_finish_prefix_marked fin_m vis1_m timer_m n )) (PreH7 : (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u )) (PreH8 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X )) (PreH9 : (lo = (csr_lo (u) (radj_row_l)))) (PreH10 : (hi = (csr_hi (u) (radj_row_l)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= i)) (PreH13 : (i <= hi)) (PreH14 : (hi <= (m_of (radj_row_l)))) (PreH15 : (0 <= u)) (PreH16 : (u < n)) (PreH17 : (n <= 2147483646)) (PreH18 : (0 <= timer_m)) (PreH19 : (timer_m <= (count_nonzero (vis1_m)))) (PreH20 : (timer_m < n)) (PreH21 : (timer_v <= timer_m)) (PreH22 : ((timer_m + 1 ) <= (count_nonzero (vis1_m)))) (PreH23 : (((@Znth Z) (u) (vis1_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u) (vis1_m) (0)) <> 0)) (PreH25 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0))) (PreH26 : (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m )),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  ((timer_p) # Int  |-> timer_m)
|--
  “ (i >= hi) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer_m ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_m n ) ”
  &&  “ (dfs1_active_sequence_extension g vis1_l fin_l timer_v vis1_m fin_m timer_m u ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer_m)) (dfs_finish_from (g) (radj_col_l) (radj_row_l) (u) (i)) X ) ”
  &&  “ (lo = (csr_lo (u) (radj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (radj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= hi) ”
  &&  “ (hi <= (m_of (radj_row_l))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= timer_m) ”
  &&  “ (timer_m <= (count_nonzero (vis1_m))) ”
  &&  “ (timer_m < n) ”
  &&  “ (timer_v <= timer_m) ”
  &&  “ ((timer_m + 1 ) <= (count_nonzero (vis1_m))) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) <> 0) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_m) (0)) <> 0)) ”
  &&  “ (dfs1_active_timer_surplus vis1_l vis1_m timer_v timer_m ) ”
  &&  (((fin + (timer_m * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i fin timer_m 0 n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  ((timer_p) # Int  |-> timer_m)
.

(* Shallow FunAssertion specs for dfs1. *)
Definition dfs1_sig : FuncSig := ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype.

Definition dfs1_low_level_spec : naive_C_Rules.Spec dfs1_sig :=
  fun F =>
ALL (g: AdjGraph),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (timer_v: Z),
ALL (X: (unit -> (KSt -> Prop))),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) =>
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)))
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) (_ : unit) =>
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (0 <= timer_v_) ”
  &&  “ (timer_v_ <= (count_nonzero (vis1_l_))) ”
  &&  “ (timer_v <= timer_v_) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_ ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
  F.

Definition dfs1_bind_spec : naive_C_Rules.Spec dfs1_sig :=
  fun F =>
ALL B : Type,
ALL (g: AdjGraph),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (timer_v: Z),
ALL (X: (B -> (KSt -> Prop))),
ALL (f: (unit -> (@ MonadErr.M  KSt B))),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) =>
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt B) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit B) ((dfs_finish (g) (u))) (f)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)))
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) (_ : unit) =>
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt B) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt B)) (f) (tt)) X ) ”
  &&  “ (0 <= timer_v_) ”
  &&  “ (timer_v_ <= (count_nonzero (vis1_l_))) ”
  &&  “ (timer_v <= timer_v_) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_ ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
  F.

Definition dfs1_high_level_spec : naive_C_Rules.Spec dfs1_sig :=
  fun F =>
ALL (g: AdjGraph),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (timer_v: Z),
ALL (X: (unit -> (KSt -> Prop))),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) =>
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v)))
  (fun '((_ as u), ((_ as n), ((_ as radj_col), ((_ as radj_row), ((_ as vis1), ((_ as fin), (_ as timer_p))))))) (_ : unit) =>
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
  F.

Definition dfs1_low_level_spec_entail_bind_spec :=
forall (B: Type) (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (B -> (KSt -> Prop))) (f: (unit -> (@ MonadErr.M  KSt B))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) ,
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt B) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit B) ((dfs_finish (g) (u))) (f)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v))
|--
EX (g_2: AdjGraph) (radj_col_l_2: (@list Z)) (radj_row_l_2: (@list Z)) (vis1_l_2: (@list Z)) (fin_l_2: (@list Z)) (timer_v_2: Z) (X_2: (unit -> (KSt -> Prop))) ,
  (“ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2 ) ”
  &&  “ (csr1_faithful g_2 radj_col_l_2 radj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2 timer_v_2 ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_2 vis1_l_2 timer_v_2 n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l_2) (fin_l_2) (timer_v_2)) (dfs_finish (g_2) (u)) X_2 ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l_2) (0)) = 0) ”
  &&  “ (0 <= timer_v_2) ”
  &&  “ (timer_v_2 <= (count_nonzero (vis1_l_2))) ”
  &&  “ (timer_v_2 < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full vis1 n vis1_l_2 )
  **  (IntArray.full fin n fin_l_2 )
  **  ((timer_p) # Int  |-> timer_v_2))
  **
  (  (EX (vis1_l__2: (@list Z))  (fin_l__2: (@list Z))  (timer_v__2: Z) ,
  “ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2 timer_v__2 ) ”
  &&  “ (dfs1_sequence_extension g_2 vis1_l_2 fin_l_2 timer_v_2 vis1_l__2 fin_l__2 timer_v__2 u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l__2 vis1_l__2 timer_v__2 n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l__2) (fin_l__2) (timer_v__2)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X_2 ) ”
  &&  “ (0 <= timer_v__2) ”
  &&  “ (timer_v__2 <= (count_nonzero (vis1_l__2))) ”
  &&  “ (timer_v_2 <= timer_v__2) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l_2 vis1_l__2 timer_v_2 timer_v__2 ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l_2) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l__2) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full vis1 n vis1_l__2 )
  **  (IntArray.full fin n fin_l__2 )
  **  ((timer_p) # Int  |-> timer_v__2))
  -*
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt B) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt B)) (f) (tt)) X ) ”
  &&  “ (0 <= timer_v_) ”
  &&  “ (timer_v_ <= (count_nonzero (vis1_l_))) ”
  &&  “ (timer_v <= timer_v_) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l vis1_l_ timer_v timer_v_ ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
.

Definition dfs1_low_level_spec_entail_high_level_spec :=
forall (g: AdjGraph) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_l: (@list Z)) (fin_l: (@list Z)) (timer_v: Z) (X: (unit -> (KSt -> Prop))) (u: Z) (n: Z) (radj_col: Z) (radj_row: Z) (vis1: Z) (fin: Z) (timer_p: Z) ,
  (“ (csr_wf1 g radj_col_l radj_row_l vis1_l fin_l ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l fin_l timer_v ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l vis1_l timer_v n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l) (fin_l) (timer_v)) (dfs_finish (g) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l) (0)) = 0) ”
  &&  “ (0 <= timer_v) ”
  &&  “ (timer_v <= (count_nonzero (vis1_l))) ”
  &&  “ (timer_v < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l )
  **  (IntArray.full fin n fin_l )
  **  ((timer_p) # Int  |-> timer_v))
|--
EX (g_2: AdjGraph) (radj_col_l_2: (@list Z)) (radj_row_l_2: (@list Z)) (vis1_l_2: (@list Z)) (fin_l_2: (@list Z)) (timer_v_2: Z) (X_2: (unit -> (KSt -> Prop))) ,
  (“ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2 ) ”
  &&  “ (csr1_faithful g_2 radj_col_l_2 radj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l_2 fin_l_2 timer_v_2 ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_2 vis1_l_2 timer_v_2 n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l_2) (fin_l_2) (timer_v_2)) (dfs_finish (g_2) (u)) X_2 ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_l_2) (0)) = 0) ”
  &&  “ (0 <= timer_v_2) ”
  &&  “ (timer_v_2 <= (count_nonzero (vis1_l_2))) ”
  &&  “ (timer_v_2 < n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full vis1 n vis1_l_2 )
  **  (IntArray.full fin n fin_l_2 )
  **  ((timer_p) # Int  |-> timer_v_2))
  **
  (  (EX (vis1_l__2: (@list Z))  (fin_l__2: (@list Z))  (timer_v__2: Z) ,
  “ (csr_wf1 g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ (dfs1_sequence_state_ready g_2 radj_col_l_2 radj_row_l_2 vis1_l__2 fin_l__2 timer_v__2 ) ”
  &&  “ (dfs1_sequence_extension g_2 vis1_l_2 fin_l_2 timer_v_2 vis1_l__2 fin_l__2 timer_v__2 u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l__2 vis1_l__2 timer_v__2 n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g_2) (radj_col_l_2) (radj_row_l_2) (vis1_l__2) (fin_l__2) (timer_v__2)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X_2 ) ”
  &&  “ (0 <= timer_v__2) ”
  &&  “ (timer_v__2 <= (count_nonzero (vis1_l__2))) ”
  &&  “ (timer_v_2 <= timer_v__2) ”
  &&  “ (dfs1_timer_surplus_preserved vis1_l_2 vis1_l__2 timer_v_2 timer_v__2 ) ”
  &&  “ forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_l_2) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l__2) (0)) <> 0)) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full vis1 n vis1_l__2 )
  **  (IntArray.full fin n fin_l__2 )
  **  ((timer_p) # Int  |-> timer_v__2))
  -*
  (EX (vis1_l_: (@list Z))  (fin_l_: (@list Z))  (timer_v_: Z) ,
  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ ) ”
  &&  “ (dfs1_sequence_extension g vis1_l fin_l timer_v vis1_l_ fin_l_ timer_v_ u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  ((timer_p) # Int  |-> timer_v_)))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.

Axiom proof_of_dfs1_safety_wit_1 : dfs1_safety_wit_1.
Axiom proof_of_dfs1_safety_wit_2 : dfs1_safety_wit_2.
Axiom proof_of_dfs1_safety_wit_3 : dfs1_safety_wit_3.
Axiom proof_of_dfs1_safety_wit_4 : dfs1_safety_wit_4.
Axiom proof_of_dfs1_safety_wit_5 : dfs1_safety_wit_5.
Axiom proof_of_dfs1_safety_wit_6 : dfs1_safety_wit_6.
Axiom proof_of_dfs1_safety_wit_7 : dfs1_safety_wit_7.
Axiom proof_of_dfs1_safety_wit_8 : dfs1_safety_wit_8.
Axiom proof_of_dfs1_safety_wit_9 : dfs1_safety_wit_9.
Axiom proof_of_dfs1_safety_wit_10 : dfs1_safety_wit_10.
Axiom proof_of_dfs1_entail_wit_1 : dfs1_entail_wit_1.
Axiom proof_of_dfs1_entail_wit_2 : dfs1_entail_wit_2.
Axiom proof_of_dfs1_entail_wit_3_1 : dfs1_entail_wit_3_1.
Axiom proof_of_dfs1_entail_wit_3_2 : dfs1_entail_wit_3_2.
Axiom proof_of_dfs1_return_wit_1 : dfs1_return_wit_1.
Axiom proof_of_dfs1_partial_solve_wit_1 : dfs1_partial_solve_wit_1.
Axiom proof_of_dfs1_partial_solve_wit_2 : dfs1_partial_solve_wit_2.
Axiom proof_of_dfs1_partial_solve_wit_3 : dfs1_partial_solve_wit_3.
Axiom proof_of_dfs1_partial_solve_wit_4 : dfs1_partial_solve_wit_4.
Axiom proof_of_dfs1_partial_solve_wit_5 : dfs1_partial_solve_wit_5.
Axiom proof_of_dfs1_partial_solve_wit_6_pure : dfs1_partial_solve_wit_6_pure.
Axiom proof_of_dfs1_partial_solve_wit_6 : dfs1_partial_solve_wit_6.
Axiom proof_of_dfs1_partial_solve_wit_7 : dfs1_partial_solve_wit_7.
Axiom proof_of_dfs1_low_level_spec_entail_bind_spec : dfs1_low_level_spec_entail_bind_spec.
Axiom proof_of_dfs1_low_level_spec_entail_high_level_spec : dfs1_low_level_spec_entail_high_level_spec.

End VC_Correct.
