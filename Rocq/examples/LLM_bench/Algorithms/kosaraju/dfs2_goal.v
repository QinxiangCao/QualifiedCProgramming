From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.

Module Specs.
Module dfs2.
Definition low_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_l: (@list Z)),
ALL (root_v: Z),
ALL (X: (unit -> (KSt -> Prop))),
ALL (root0: Z),
ALL (n0: Z),
ALL (u0: Z),
ALL (fadj_col0: Z),
ALL (fadj_row0: Z),
ALL (vis20: Z),
ALL (sid0: Z),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
(orp
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (((@Znth Z) (u0) (vis2_l_) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_l_ )
  **  (IntArray.full sid0 n0 sid_l_ )))
  F.
Definition bind_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_l: (@list Z)),
ALL (root_v: Z),
ALL (root0: Z),
ALL (X: (B -> (KSt -> Prop))),
ALL (f: (unit -> (@ MonadErr.M  KSt B))),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt B) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit B) ((dfs_scc (g) (root) (u))) (f)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt B) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt B)) (f) (tt)) X ) ”
  &&  “ (((@Znth Z) (u) (vis2_l_) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
  F.
Definition phase2_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_before_l: (@list Z)),
ALL (sid_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (order_l: (@list Z)),
ALL (timer_v: Z),
ALL (k: Z),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (u = root) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (sid_l) (0)) = root) ”
  &&  “ (sid_l = ((@replace_Znth Z) (root) (root) (sid_before_l))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l sid_before_l timer_v n k ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root root n ) ”
  &&  “ (dfs2_phase2_post g n vis2_l sid_l vis2_l_ sid_l_ root ) ”
  &&  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l_ sid_l_ timer_v n (k + 1 ) ) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_l: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
(orp
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root u n ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
  F.
End dfs2.
End Specs.

Module FnPtrSpec.
Module dfs2.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.bind_spec.
Definition phase2_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.phase2_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.high_level_spec.
End dfs2.
End FnPtrSpec.

(*----- Function dfs2 -----*)

Definition dfs2_safety_wit_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs2_safety_wit_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs2_safety_wit_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u fadj_row_l 0))
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition dfs2_safety_wit_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u fadj_row_l 0))
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs2_safety_wit_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u fadj_row_l 0))
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition dfs2_safety_wit_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u fadj_row_l 0))
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs2_safety_wit_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n0)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH5 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH6 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH7 : (0 <= lo)) (PreH8 : (lo <= i)) (PreH9 : (i < hi)) (PreH10 : (hi <= (m_of (fadj_row_l)))) (PreH11 : (0 <= u0)) (PreH12 : (u0 < n0)) (PreH13 : (0 <= root0)) (PreH14 : (root0 < n0)) (PreH15 : (n0 <= 2147483646)) (PreH16 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH17 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH18 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH19 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH20 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH23 : (0 <= v)) (PreH24 : (v < n0)) (PreH25 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs2_safety_wit_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_l_ )
  **  (IntArray.full sid0 n0 sid_l_ )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition dfs2_safety_wit_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_l_ )
  **  (IntArray.full sid0 n0 sid_l_ )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs2_safety_wit_10 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis2_m 0) <> 0)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH24 : (0 <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition dfs2_safety_wit_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis2_m 0) <> 0)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH24 : (0 <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs2_entail_wit_1_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  EX (vis2_m: (@list Z))  (sid_m: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u fadj_row_l 0))) X ) ”
  &&  “ ((Znth u fadj_row_l 0) = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= (Znth u fadj_row_l 0)) ”
  &&  “ ((Znth u fadj_row_l 0) <= (Znth u fadj_row_l 0)) ”
  &&  “ ((Znth u fadj_row_l 0) <= (Znth (u + 1 ) fadj_row_l 0)) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (j : Z), ((((Znth u fadj_row_l 0) <= j) /\ (j < (Znth u fadj_row_l 0))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  TT && emp 
|--
  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (((@replace_Znth Z) (root) (1) (vis2_l))) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (root) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (root) (sid_l) (0)))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (root) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (root) (1) (vis2_l))) (0)) <> 0))) ”
  &&  “ (((@Znth Z) (root0) (((@replace_Znth Z) (root0) (1) (vis2_l))) (0)) <> 0) ”
  &&  “ forall (j : Z), ((((Znth root fadj_row_l 0) <= j) /\ (j < (Znth root fadj_row_l 0))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (((@replace_Znth Z) (root) (1) (vis2_l))) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (((@replace_Znth Z) (root0) (1) (vis2_l))) (0)) <> 0) ”
  &&  “ ((Znth (root0 + 1 ) fadj_row_l 0) <= (m_of (fadj_row_l))) ”
  &&  “ ((Znth root0 fadj_row_l 0) <= (Znth (root0 + 1 ) fadj_row_l 0)) ”
  &&  “ (0 <= (Znth root0 fadj_row_l 0)) ”
  &&  “ ((Znth (root0 + 1 ) fadj_row_l 0) = (csr_hi (root0) (fadj_row_l))) ”
  &&  “ ((Znth root0 fadj_row_l 0) = (csr_lo (root0) (fadj_row_l))) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Z) (root0) (1) (vis2_l))) (((@replace_Znth Z) (root0) ((Znth root0 sid_l 0)) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (root0) ((Znth root0 fadj_row_l 0))) X ) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Z) (root0) (1) (vis2_l)) ((@replace_Znth Z) (root0) ((Znth root0 sid_l 0)) (sid_l)) ) ”
  &&  emp
).

Definition dfs2_entail_wit_1_1_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (((@replace_Znth Z) (root) (1) (vis2_l))) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (root) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (root) (sid_l) (0))))))
.

Definition dfs2_entail_wit_1_1_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (root) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (w) (sid_l) (0)))))
.

Definition dfs2_entail_wit_1_1_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (root) (1) (vis2_l))) (0)) <> 0)))
.

Definition dfs2_entail_wit_1_1_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (((@Znth Z) (root0) (((@replace_Znth Z) (root0) (1) (vis2_l))) (0)) <> 0)
.

Definition dfs2_entail_wit_1_1_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  forall (j : Z), ((((Znth root fadj_row_l 0) <= j) /\ (j < (Znth root fadj_row_l 0))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (((@replace_Znth Z) (root) (1) (vis2_l))) (0)) <> 0))
.

Definition dfs2_entail_wit_1_1_split_goal_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (((@Znth Z) (root0) (((@replace_Znth Z) (root0) (1) (vis2_l))) (0)) <> 0)
.

Definition dfs2_entail_wit_1_1_split_goal_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((Znth (root0 + 1 ) fadj_row_l 0) <= (m_of (fadj_row_l)))
.

Definition dfs2_entail_wit_1_1_split_goal_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((Znth root0 fadj_row_l 0) <= (Znth (root0 + 1 ) fadj_row_l 0))
.

Definition dfs2_entail_wit_1_1_split_goal_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (0 <= (Znth root0 fadj_row_l 0))
.

Definition dfs2_entail_wit_1_1_split_goal_10 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((Znth (root0 + 1 ) fadj_row_l 0) = (csr_hi (root0) (fadj_row_l)))
.

Definition dfs2_entail_wit_1_1_split_goal_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((Znth root0 fadj_row_l 0) = (csr_lo (root0) (fadj_row_l)))
.

Definition dfs2_entail_wit_1_1_split_goal_12 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Z) (root0) (1) (vis2_l))) (((@replace_Znth Z) (root0) ((Znth root0 sid_l 0)) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (root0) ((Znth root0 fadj_row_l 0))) X )
.

Definition dfs2_entail_wit_1_1_split_goal_13 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Z) (root0) (1) (vis2_l)) ((@replace_Znth Z) (root0) ((Znth root0 sid_l 0)) (sid_l)) )
.

Definition dfs2_entail_wit_1_2 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  EX (vis2_m: (@list Z))  (sid_m: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u fadj_row_l 0))) X ) ”
  &&  “ ((Znth u fadj_row_l 0) = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= (Znth u fadj_row_l 0)) ”
  &&  “ ((Znth u fadj_row_l 0) <= (Znth u fadj_row_l 0)) ”
  &&  “ ((Znth u fadj_row_l 0) <= (Znth (u + 1 ) fadj_row_l 0)) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (j : Z), ((((Znth u fadj_row_l 0) <= j) /\ (j < (Znth u fadj_row_l 0))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  TT && emp 
|--
  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (((@replace_Znth Z) (u) (1) (vis2_l))) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (root) (sid_l) (0)))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) (1) (vis2_l))) (0)) <> 0))) ”
  &&  “ (((@Znth Z) (root0) (((@replace_Znth Z) (u0) (1) (vis2_l))) (0)) <> 0) ”
  &&  “ forall (j : Z), ((((Znth u fadj_row_l 0) <= j) /\ (j < (Znth u fadj_row_l 0))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (((@replace_Znth Z) (u) (1) (vis2_l))) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (u0) (((@replace_Znth Z) (u0) (1) (vis2_l))) (0)) <> 0) ”
  &&  “ ((Znth (u0 + 1 ) fadj_row_l 0) <= (m_of (fadj_row_l))) ”
  &&  “ ((Znth u0 fadj_row_l 0) <= (Znth (u0 + 1 ) fadj_row_l 0)) ”
  &&  “ (0 <= (Znth u0 fadj_row_l 0)) ”
  &&  “ ((Znth (u0 + 1 ) fadj_row_l 0) = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ ((Znth u0 fadj_row_l 0) = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Z) (u0) (1) (vis2_l))) (((@replace_Znth Z) (u0) ((Znth root0 sid_l 0)) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u0 fadj_row_l 0))) X ) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Z) (u0) (1) (vis2_l)) ((@replace_Znth Z) (u0) ((Znth root0 sid_l 0)) (sid_l)) ) ”
  &&  emp
).

Definition dfs2_entail_wit_1_2_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (((@replace_Znth Z) (u) (1) (vis2_l))) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (root) (sid_l) (0))))))
.

Definition dfs2_entail_wit_1_2_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l))) (0)) = ((@Znth Z) (w) (sid_l) (0)))))
.

Definition dfs2_entail_wit_1_2_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (((@replace_Znth Z) (u) (1) (vis2_l))) (0)) <> 0)))
.

Definition dfs2_entail_wit_1_2_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (((@Znth Z) (root0) (((@replace_Znth Z) (u0) (1) (vis2_l))) (0)) <> 0)
.

Definition dfs2_entail_wit_1_2_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  forall (j : Z), ((((Znth u fadj_row_l 0) <= j) /\ (j < (Znth u fadj_row_l 0))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (((@replace_Znth Z) (u) (1) (vis2_l))) (0)) <> 0))
.

Definition dfs2_entail_wit_1_2_split_goal_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (((@Znth Z) (u0) (((@replace_Znth Z) (u0) (1) (vis2_l))) (0)) <> 0)
.

Definition dfs2_entail_wit_1_2_split_goal_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((Znth (u0 + 1 ) fadj_row_l 0) <= (m_of (fadj_row_l)))
.

Definition dfs2_entail_wit_1_2_split_goal_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((Znth u0 fadj_row_l 0) <= (Znth (u0 + 1 ) fadj_row_l 0))
.

Definition dfs2_entail_wit_1_2_split_goal_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (0 <= (Znth u0 fadj_row_l 0))
.

Definition dfs2_entail_wit_1_2_split_goal_10 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((Znth (u0 + 1 ) fadj_row_l 0) = (csr_hi (u0) (fadj_row_l)))
.

Definition dfs2_entail_wit_1_2_split_goal_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((Znth u0 fadj_row_l 0) = (csr_lo (u0) (fadj_row_l)))
.

Definition dfs2_entail_wit_1_2_split_goal_12 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (((@replace_Znth Z) (u0) (1) (vis2_l))) (((@replace_Znth Z) (u0) ((Znth root0 sid_l 0)) (sid_l))) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((Znth u0 fadj_row_l 0))) X )
.

Definition dfs2_entail_wit_1_2_split_goal_13 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (csr_wf2 g fadj_col_l fadj_row_l ((@replace_Znth Z) (u0) (1) (vis2_l)) ((@replace_Znth Z) (u0) ((Znth root0 sid_l 0)) (sid_l)) )
.

Definition dfs2_entail_wit_2 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X ) ”
  &&  “ (lo = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i < hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  “ (0 <= (Znth i fadj_col_l 0)) ”
  &&  “ ((Znth i fadj_col_l 0) < n0) ”
  &&  “ ((Znth i fadj_col_l 0) = ((@Znth Z) (i) (fadj_col_l) (0))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  TT && emp 
|--
  “ ((Znth i fadj_col_l 0) < n0) ”
  &&  “ (0 <= (Znth i fadj_col_l 0)) ”
  &&  emp
).

Definition dfs2_entail_wit_2_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  ((Znth i fadj_col_l 0) < n0)
.

Definition dfs2_entail_wit_2_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  (0 <= (Znth i fadj_col_l 0))
.

Definition dfs2_entail_wit_3_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_l_ )
  **  (IntArray.full sid0 n0 sid_l_ )
|--
  EX (vis2_m_2: (@list Z))  (sid_m_2: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2 ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m_2) (sid_m_2) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))) X ) ”
  &&  “ (lo = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m_2) (0)) <> 0) ”
  &&  “ forall (j : Z), (((lo <= j) /\ (j < (i + 1 ))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m_2) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m_2) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m_2) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m_2) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m_2) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m_2) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m_2 )
  **  (IntArray.full sid0 n0 sid_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  TT && emp 
|--
  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0))) ”
  &&  “ (((@Znth Z) (root0) (vis2_l_) (0)) <> 0) ”
  &&  “ forall (j : Z), (((lo <= j) /\ (j < (i + 1 ))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_l_) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (u0) (vis2_l_) (0)) <> 0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))) X ) ”
  &&  emp
).

Definition dfs2_entail_wit_3_1_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))
.

Definition dfs2_entail_wit_3_1_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0)))))
.

Definition dfs2_entail_wit_3_1_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))
.

Definition dfs2_entail_wit_3_1_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (((@Znth Z) (root0) (vis2_l_) (0)) <> 0)
.

Definition dfs2_entail_wit_3_1_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  forall (j : Z), (((lo <= j) /\ (j < (i + 1 ))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_l_) (0)) <> 0))
.

Definition dfs2_entail_wit_3_1_split_goal_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (((@Znth Z) (u0) (vis2_l_) (0)) <> 0)
.

Definition dfs2_entail_wit_3_1_split_goal_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH2 : ((adj_verts (g)) = n0)) (PreH3 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 )))) (tt)) X )) (PreH4 : (((@Znth Z) (v) (vis2_l_) (0)) <> 0)) (PreH5 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0)))) (PreH6 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_m) (0)))))) (PreH7 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_m) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_m) (0))))))) (PreH8 : ((Znth v vis2_m 0) = 0)) (PreH9 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : ((adj_verts (g)) = n0)) (PreH12 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH13 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH14 : (0 <= lo)) (PreH15 : (lo <= i)) (PreH16 : (i < hi)) (PreH17 : (hi <= (m_of (fadj_row_l)))) (PreH18 : (0 <= u0)) (PreH19 : (u0 < n0)) (PreH20 : (0 <= root0)) (PreH21 : (root0 < n0)) (PreH22 : (n0 <= 2147483646)) (PreH23 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH24 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH25 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH26 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH27 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH28 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH29 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH30 : (0 <= v)) (PreH31 : (v < n0)) (PreH32 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))) X )
.

Definition dfs2_entail_wit_3_2 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis2_m 0) <> 0)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH24 : (0 <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  EX (vis2_m_2: (@list Z))  (sid_m_2: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2 ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m_2) (sid_m_2) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))) X ) ”
  &&  “ (lo = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m_2) (0)) <> 0) ”
  &&  “ forall (j : Z), (((lo <= j) /\ (j < (i + 1 ))) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m_2) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m_2) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m_2) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m_2) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m_2) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m_2) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m_2 )
  **  (IntArray.full sid0 n0 sid_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis2_m 0) <> 0)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH24 : (0 <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  TT && emp 
|--
  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))) X ) ”
  &&  emp
).

Definition dfs2_entail_wit_3_2_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis2_m 0) <> 0)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH24 : (0 <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))) X )
.

Definition dfs2_return_wit_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
|--
  EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (((@Znth Z) (u0) (vis2_l_) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_l_ )
  **  (IntArray.full sid0 n0 sid_l_ )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  TT && emp 
|--
  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  emp
).

Definition dfs2_return_wit_1_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i >= hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X )
.

Definition dfs2_partial_solve_wit_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (((vis2 + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i vis2 u 0 n vis2_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
.

Definition dfs2_partial_solve_wit_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (((vis2 + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i vis2 u 0 n vis2_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
.

Definition dfs2_partial_solve_wit_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (((sid + (root * sizeof(INT)))) # Int  |-> (Znth root sid_l 0))
  **  (IntArray.missing_i sid root 0 n sid_l )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
.

Definition dfs2_partial_solve_wit_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (IntArray.full sid n sid_l )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (((sid + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i sid u 0 n sid_l )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
.

Definition dfs2_partial_solve_wit_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (((sid + (root * sizeof(INT)))) # Int  |-> (Znth root sid_l 0))
  **  (IntArray.missing_i sid root 0 n sid_l )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
.

Definition dfs2_partial_solve_wit_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (IntArray.full sid n sid_l )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (((sid + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i sid u 0 n sid_l )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
.

Definition dfs2_partial_solve_wit_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (((fadj_row + (u * sizeof(INT)))) # Int  |-> (Znth u fadj_row_l 0))
  **  (IntArray.missing_i fadj_row u 0 (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
.

Definition dfs2_partial_solve_wit_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (((fadj_row + (u * sizeof(INT)))) # Int  |-> (Znth u fadj_row_l 0))
  **  (IntArray.missing_i fadj_row u 0 (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
.

Definition dfs2_partial_solve_wit_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (u = root)),
  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (((fadj_row + ((u + 1 ) * sizeof(INT)))) # Int  |-> (Znth (u + 1 ) fadj_row_l 0))
  **  (IntArray.missing_i fadj_row (u + 1 ) 0 (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
.

Definition dfs2_partial_solve_wit_10 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X )) (PreH5 : (0 <= u)) (PreH6 : (u < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root0 = root)) (PreH10 : (n <= 2147483646)) (PreH11 : (((@Znth Z) (u) (vis2_l) (0)) = 0)) (PreH12 : (n0 = n)) (PreH13 : (u0 = u)) (PreH14 : (fadj_col0 = fadj_col)) (PreH15 : (fadj_row0 = fadj_row)) (PreH16 : (vis20 = vis2)) (PreH17 : (sid0 = sid)) (PreH18 : (((@Znth Z) (root) (vis2_l) (0)) <> 0)),
  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (((fadj_row + ((u + 1 ) * sizeof(INT)))) # Int  |-> (Znth (u + 1 ) fadj_row_l 0))
  **  (IntArray.missing_i fadj_row (u + 1 ) 0 (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n ((@replace_Znth Z) (u) ((Znth root sid_l 0)) (sid_l)) )
  **  (IntArray.full vis2 n ((@replace_Znth Z) (u) (1) (vis2_l)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
.

Definition dfs2_partial_solve_wit_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z)  (PreH1 : (i < hi)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i <= hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))),
  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ (i < hi) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X ) ”
  &&  “ (lo = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (((fadj_col0 + (i * sizeof(INT)))) # Int  |-> (Znth i fadj_col_l 0))
  **  (IntArray.missing_i fadj_col0 i 0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
.

Definition dfs2_partial_solve_wit_12 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : ((adj_verts (g)) = n0)) (PreH4 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH5 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH6 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH7 : (0 <= lo)) (PreH8 : (lo <= i)) (PreH9 : (i < hi)) (PreH10 : (hi <= (m_of (fadj_row_l)))) (PreH11 : (0 <= u0)) (PreH12 : (u0 < n0)) (PreH13 : (0 <= root0)) (PreH14 : (root0 < n0)) (PreH15 : (n0 <= 2147483646)) (PreH16 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH17 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH18 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH19 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH20 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH23 : (0 <= v)) (PreH24 : (v < n0)) (PreH25 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X ) ”
  &&  “ (lo = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i < hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n0) ”
  &&  “ (v = ((@Znth Z) (i) (fadj_col_l) (0))) ”
  &&  (((vis20 + (v * sizeof(INT)))) # Int  |-> (Znth v vis2_m 0))
  **  (IntArray.missing_i vis20 v 0 n0 vis2_m )
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
.

Definition dfs2_partial_solve_wit_13_pure :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis2_m 0) = 0)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH24 : (0 <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))))) X ) ”
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (root0 <= INT_MAX)) (PreH5 : (u0 <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n0 <= INT_MAX)) (PreH8 : (v >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (root0 >= INT_MIN)) (PreH12 : (u0 >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n0 >= INT_MIN)) (PreH15 : ((Znth v vis2_m 0) = 0)) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : ((adj_verts (g)) = n0)) (PreH19 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH20 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH21 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH22 : (0 <= lo)) (PreH23 : (lo <= i)) (PreH24 : (i < hi)) (PreH25 : (hi <= (m_of (fadj_row_l)))) (PreH26 : (0 <= u0)) (PreH27 : (u0 < n0)) (PreH28 : (0 <= root0)) (PreH29 : (root0 < n0)) (PreH30 : (n0 <= 2147483646)) (PreH31 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH32 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH33 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH34 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH35 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH36 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH37 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH38 : (0 <= v)) (PreH39 : (v < n0)) (PreH40 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))))) X ) ”
).

Definition dfs2_partial_solve_wit_13_pure_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (root0 <= INT_MAX)) (PreH5 : (u0 <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (n0 <= INT_MAX)) (PreH8 : (v >= INT_MIN)) (PreH9 : (hi >= INT_MIN)) (PreH10 : (lo >= INT_MIN)) (PreH11 : (root0 >= INT_MIN)) (PreH12 : (u0 >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (n0 >= INT_MIN)) (PreH15 : ((Znth v vis2_m 0) = 0)) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : ((adj_verts (g)) = n0)) (PreH19 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH20 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH21 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH22 : (0 <= lo)) (PreH23 : (lo <= i)) (PreH24 : (i < hi)) (PreH25 : (hi <= (m_of (fadj_row_l)))) (PreH26 : (0 <= u0)) (PreH27 : (u0 < n0)) (PreH28 : (0 <= root0)) (PreH29 : (root0 < n0)) (PreH30 : (n0 <= 2147483646)) (PreH31 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH32 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH33 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH34 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH35 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH36 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH37 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH38 : (0 <= v)) (PreH39 : (v < n0)) (PreH40 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u0)
  **  ((( &( "root" ) )) # Int  |-> root0)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col0)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row0)
  **  ((( &( "vis2" ) )) # Ptr  |-> vis20)
  **  ((( &( "sid" ) )) # Ptr  |-> sid0)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))))) X ) ”
.

Definition dfs2_partial_solve_wit_13_aux :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) (vis2_m: (@list Z)) (sid_m: (@list Z)) (i: Z) (lo: Z) (hi: Z) (v: Z)  (PreH1 : ((Znth v vis2_m 0) = 0)) (PreH2 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : ((adj_verts (g)) = n0)) (PreH5 : ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X )) (PreH6 : (lo = (csr_lo (u0) (fadj_row_l)))) (PreH7 : (hi = (csr_hi (u0) (fadj_row_l)))) (PreH8 : (0 <= lo)) (PreH9 : (lo <= i)) (PreH10 : (i < hi)) (PreH11 : (hi <= (m_of (fadj_row_l)))) (PreH12 : (0 <= u0)) (PreH13 : (u0 < n0)) (PreH14 : (0 <= root0)) (PreH15 : (root0 < n0)) (PreH16 : (n0 <= 2147483646)) (PreH17 : (((@Znth Z) (u0) (vis2_l) (0)) = 0)) (PreH18 : (((@Znth Z) (u0) (vis2_m) (0)) <> 0)) (PreH19 : forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0))) (PreH20 : (((@Znth Z) (root0) (vis2_m) (0)) <> 0)) (PreH21 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0)))) (PreH22 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0)))))) (PreH23 : forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0))))))) (PreH24 : (0 <= v)) (PreH25 : (v < n0)) (PreH26 : (v = ((@Znth Z) (i) (fadj_col_l) (0)))),
  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full sid0 n0 sid_m )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_scc (g) (root0) (v))) ((dfs_scc_fromK (g) (fadj_col_l) (fadj_row_l) (root0) (u0) ((i + 1 ))))) X ) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (root0 = root0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (v) (vis2_m) (0)) = 0) ”
  &&  “ (((@Znth Z) (root0) (vis2_m) (0)) <> 0) ”
  &&  “ ((Znth v vis2_m 0) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_m) (sid_m) (root_v)) (dfs_scc_from (g) (fadj_col_l) (fadj_row_l) (root0) (u0) (i)) X ) ”
  &&  “ (lo = (csr_lo (u0) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u0) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= i) ”
  &&  “ (i < hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 < n0) ”
  &&  “ (0 <= root0) ”
  &&  “ (root0 < n0) ”
  &&  “ (n0 <= 2147483646) ”
  &&  “ (((@Znth Z) (u0) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (u0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (j : Z), (((lo <= j) /\ (j < i)) -> (((@Znth Z) (((@Znth Z) (j) (fadj_col_l) (0))) (vis2_m) (0)) <> 0)) ”
  &&  “ (((@Znth Z) (root0) (vis2_m) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_m) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_m) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_m) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n0) ”
  &&  “ (v = ((@Znth Z) (i) (fadj_col_l) (0))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_m )
  **  (IntArray.full sid0 n0 sid_m )
.

Definition dfs2_partial_solve_wit_13 := dfs2_partial_solve_wit_13_pure -> dfs2_partial_solve_wit_13_aux.

(* Shallow FunAssertion specs for dfs2. *)
Definition dfs2_sig : FuncSig := ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype.

Definition dfs2_low_level_spec : naive_C_Rules.Spec dfs2_sig :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_l: (@list Z)),
ALL (root_v: Z),
ALL (X: (unit -> (KSt -> Prop))),
ALL (root0: Z),
ALL (n0: Z),
ALL (u0: Z),
ALL (fadj_col0: Z),
ALL (fadj_row0: Z),
ALL (vis20: Z),
ALL (sid0: Z),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
(orp
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) (dfs_scc (g) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ ((adj_verts (g)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (((@Znth Z) (u0) (vis2_l_) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l )
  **  (IntArray.full vis20 n0 vis2_l_ )
  **  (IntArray.full sid0 n0 sid_l_ )))
  F.

Definition dfs2_bind_spec : naive_C_Rules.Spec dfs2_sig :=
  fun F =>
ALL B : Type,
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_l: (@list Z)),
ALL (root_v: Z),
ALL (root0: Z),
ALL (X: (B -> (KSt -> Prop))),
ALL (f: (unit -> (@ MonadErr.M  KSt B))),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt B) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit B) ((dfs_scc (g) (root) (u))) (f)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt B) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt B)) (f) (tt)) X ) ”
  &&  “ (((@Znth Z) (u) (vis2_l_) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
  F.

Definition dfs2_phase2_spec : naive_C_Rules.Spec dfs2_sig :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis1_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_before_l: (@list Z)),
ALL (sid_l: (@list Z)),
ALL (fin_l: (@list Z)),
ALL (order_l: (@list Z)),
ALL (timer_v: Z),
ALL (k: Z),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (u = root) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (sid_l) (0)) = root) ”
  &&  “ (sid_l = ((@replace_Znth Z) (root) (root) (sid_before_l))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l sid_before_l timer_v n k ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root root n ) ”
  &&  “ (dfs2_phase2_post g n vis2_l sid_l vis2_l_ sid_l_ root ) ”
  &&  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l_ sid_l_ timer_v n (k + 1 ) ) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
  F.

Definition dfs2_high_level_spec : naive_C_Rules.Spec dfs2_sig :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (vis2_l: (@list Z)),
ALL (sid_l: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) =>
(orp
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))))
  (fun '((_ as root), ((_ as u), ((_ as n), ((_ as fadj_col), ((_ as fadj_row), ((_ as vis2), (_ as sid))))))) (_ : unit) =>
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root u n ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
  F.

Definition dfs2_low_level_spec_entail_bind_spec :=
forall (B: Type) (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root_v: Z) (root0: Z) (X: (B -> (KSt -> Prop))) (f: (unit -> (@ MonadErr.M  KSt B))) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z) ,
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt B) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l) (sid_l) (root_v)) ((@Monad.bind ( MonadErr.M  KSt) _ unit B) ((dfs_scc (g) (root) (u))) (f)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))
|--
EX (g_2: AdjGraph) (fadj_col_l_2: (@list Z)) (fadj_row_l_2: (@list Z)) (vis2_l_2: (@list Z)) (sid_l_2: (@list Z)) (root_v_2: Z) (X_2: (unit -> (KSt -> Prop))) (root0_2: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) ,
(orp
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2 ) ”
  &&  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v_2)) (dfs_scc (g_2) (root) (u)) X_2 ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0_2 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l_2) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis2 n vis2_l_2 )
  **  (IntArray.full sid n sid_l_2 ))
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2 ) ”
  &&  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v_2)) (dfs_scc (g_2) (root) (u)) X_2 ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0_2 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l_2) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l_2) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis2 n vis2_l_2 )
  **  (IntArray.full sid n sid_l_2 )))
  **
  (  (EX (vis2_l__2: (@list Z))  (sid_l__2: (@list Z)) ,
  “ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l__2 sid_l__2 ) ”
  &&  “ ((adj_verts (g_2)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l__2) (sid_l__2) (root_v_2)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X_2 ) ”
  &&  “ (((@Znth Z) (u0) (vis2_l__2) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_2) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l__2) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_2) (0)) <> 0) -> (((@Znth Z) (w) (sid_l__2) (0)) = ((@Znth Z) (w) (sid_l_2) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l__2) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l_2) (0)) = 0) -> (((@Znth Z) (w) (sid_l__2) (0)) = ((@Znth Z) (root0_2) (sid_l_2) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis20 n0 vis2_l__2 )
  **  (IntArray.full sid0 n0 sid_l__2 ))
  -*
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((@safeExec KSt B) (pre_dfs2 (g) (fadj_col_l) (fadj_row_l) (vis2_l_) (sid_l_) (root_v)) ((@applyf unit (@ MonadErr.M  KSt B)) (f) (tt)) X ) ”
  &&  “ (((@Znth Z) (u) (vis2_l_) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l_) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l) (0)) <> 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (w) (sid_l) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n)) -> ((((@Znth Z) (w) (vis2_l_) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l) (0)) = 0) -> (((@Znth Z) (w) (sid_l_) (0)) = ((@Znth Z) (root0) (sid_l) (0)))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
.

Definition dfs2_low_level_spec_entail_phase2_spec :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis1_l: (@list Z)) (vis2_l: (@list Z)) (sid_before_l: (@list Z)) (sid_l: (@list Z)) (fin_l: (@list Z)) (order_l: (@list Z)) (timer_v: Z) (k: Z) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z) ,
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (u = root) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (sid_l) (0)) = root) ”
  &&  “ (sid_l = ((@replace_Znth Z) (root) (root) (sid_before_l))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l sid_before_l timer_v n k ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))
|--
EX (g_2: AdjGraph) (fadj_col_l_2: (@list Z)) (fadj_row_l_2: (@list Z)) (vis2_l_2: (@list Z)) (sid_l_2: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) ,
(orp
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2 ) ”
  &&  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l_2) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis2 n vis2_l_2 )
  **  (IntArray.full sid n sid_l_2 ))
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2 ) ”
  &&  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l_2) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l_2) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis2 n vis2_l_2 )
  **  (IntArray.full sid n sid_l_2 )))
  **
  (  (EX (vis2_l__2: (@list Z))  (sid_l__2: (@list Z)) ,
  “ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l__2 sid_l__2 ) ”
  &&  “ ((adj_verts (g_2)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l__2) (sid_l__2) (root_v)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (((@Znth Z) (u0) (vis2_l__2) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_2) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l__2) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_2) (0)) <> 0) -> (((@Znth Z) (w) (sid_l__2) (0)) = ((@Znth Z) (w) (sid_l_2) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l__2) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l_2) (0)) = 0) -> (((@Znth Z) (w) (sid_l__2) (0)) = ((@Znth Z) (root0) (sid_l_2) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis20 n0 vis2_l__2 )
  **  (IntArray.full sid0 n0 sid_l__2 ))
  -*
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root root n ) ”
  &&  “ (dfs2_phase2_post g n vis2_l sid_l vis2_l_ sid_l_ root ) ”
  &&  “ (phase2_sequence_residual_refinement g fin_l order_l vis1_l vis2_l_ sid_l_ timer_v n (k + 1 ) ) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
.

Definition dfs2_low_level_spec_entail_high_level_spec :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (vis2_l: (@list Z)) (sid_l: (@list Z)) (root: Z) (u: Z) (n: Z) (fadj_col: Z) (fadj_row: Z) (vis2: Z) (sid: Z) ,
(orp
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l ))
  (“ (csr_wf2 g fadj_col_l fadj_row_l vis2_l sid_l ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_l) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l )
  **  (IntArray.full sid n sid_l )))
|--
EX (g_2: AdjGraph) (fadj_col_l_2: (@list Z)) (fadj_row_l_2: (@list Z)) (vis2_l_2: (@list Z)) (sid_l_2: (@list Z)) (root_v: Z) (X: (unit -> (KSt -> Prop))) (root0: Z) (n0: Z) (u0: Z) (fadj_col0: Z) (fadj_row0: Z) (vis20: Z) (sid0: Z) ,
(orp
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2 ) ”
  &&  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l_2) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (u = root) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis2 n vis2_l_2 )
  **  (IntArray.full sid n sid_l_2 ))
  (“ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l_2 sid_l_2 ) ”
  &&  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l_2) (sid_l_2) (root_v)) (dfs_scc (g_2) (root) (u)) X ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root0 = root) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis2_l_2) (0)) = 0) ”
  &&  “ (n0 = n) ”
  &&  “ (u0 = u) ”
  &&  “ (fadj_col0 = fadj_col) ”
  &&  “ (fadj_row0 = fadj_row) ”
  &&  “ (vis20 = vis2) ”
  &&  “ (sid0 = sid) ”
  &&  “ (((@Znth Z) (root) (vis2_l_2) (0)) <> 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis2 n vis2_l_2 )
  **  (IntArray.full sid n sid_l_2 )))
  **
  (  (EX (vis2_l__2: (@list Z))  (sid_l__2: (@list Z)) ,
  “ (csr_wf2 g_2 fadj_col_l_2 fadj_row_l_2 vis2_l__2 sid_l__2 ) ”
  &&  “ ((adj_verts (g_2)) = n0) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs2 (g_2) (fadj_col_l_2) (fadj_row_l_2) (vis2_l__2) (sid_l__2) (root_v)) ((@Monad.ret ( MonadErr.M  KSt) _ unit) (tt)) X ) ”
  &&  “ (((@Znth Z) (u0) (vis2_l__2) (0)) <> 0) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_2) (0)) <> 0) -> (((@Znth Z) (w) (vis2_l__2) (0)) <> 0))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l_2) (0)) <> 0) -> (((@Znth Z) (w) (sid_l__2) (0)) = ((@Znth Z) (w) (sid_l_2) (0))))) ”
  &&  “ forall (w : Z), (((0 <= w) /\ (w < n0)) -> ((((@Znth Z) (w) (vis2_l__2) (0)) <> 0) -> ((((@Znth Z) (w) (vis2_l_2) (0)) = 0) -> (((@Znth Z) (w) (sid_l__2) (0)) = ((@Znth Z) (root0) (sid_l_2) (0)))))) ”
  &&  (IntArray.full fadj_col0 (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row0 (n0 + 1 ) fadj_row_l_2 )
  **  (IntArray.full vis20 n0 vis2_l__2 )
  **  (IntArray.full sid0 n0 sid_l__2 ))
  -*
  (EX (vis2_l_: (@list Z))  (sid_l_: (@list Z)) ,
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_l sid_l vis2_l_ sid_l_ root u n ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.

Axiom proof_of_dfs2_safety_wit_1 : dfs2_safety_wit_1.
Axiom proof_of_dfs2_safety_wit_2 : dfs2_safety_wit_2.
Axiom proof_of_dfs2_safety_wit_3 : dfs2_safety_wit_3.
Axiom proof_of_dfs2_safety_wit_4 : dfs2_safety_wit_4.
Axiom proof_of_dfs2_safety_wit_5 : dfs2_safety_wit_5.
Axiom proof_of_dfs2_safety_wit_6 : dfs2_safety_wit_6.
Axiom proof_of_dfs2_safety_wit_7 : dfs2_safety_wit_7.
Axiom proof_of_dfs2_safety_wit_8 : dfs2_safety_wit_8.
Axiom proof_of_dfs2_safety_wit_9 : dfs2_safety_wit_9.
Axiom proof_of_dfs2_safety_wit_10 : dfs2_safety_wit_10.
Axiom proof_of_dfs2_safety_wit_11 : dfs2_safety_wit_11.
Axiom proof_of_dfs2_entail_wit_1_1 : dfs2_entail_wit_1_1.
Axiom proof_of_dfs2_entail_wit_1_2 : dfs2_entail_wit_1_2.
Axiom proof_of_dfs2_entail_wit_2 : dfs2_entail_wit_2.
Axiom proof_of_dfs2_entail_wit_3_1 : dfs2_entail_wit_3_1.
Axiom proof_of_dfs2_entail_wit_3_2 : dfs2_entail_wit_3_2.
Axiom proof_of_dfs2_return_wit_1 : dfs2_return_wit_1.
Axiom proof_of_dfs2_partial_solve_wit_1 : dfs2_partial_solve_wit_1.
Axiom proof_of_dfs2_partial_solve_wit_2 : dfs2_partial_solve_wit_2.
Axiom proof_of_dfs2_partial_solve_wit_3 : dfs2_partial_solve_wit_3.
Axiom proof_of_dfs2_partial_solve_wit_4 : dfs2_partial_solve_wit_4.
Axiom proof_of_dfs2_partial_solve_wit_5 : dfs2_partial_solve_wit_5.
Axiom proof_of_dfs2_partial_solve_wit_6 : dfs2_partial_solve_wit_6.
Axiom proof_of_dfs2_partial_solve_wit_7 : dfs2_partial_solve_wit_7.
Axiom proof_of_dfs2_partial_solve_wit_8 : dfs2_partial_solve_wit_8.
Axiom proof_of_dfs2_partial_solve_wit_9 : dfs2_partial_solve_wit_9.
Axiom proof_of_dfs2_partial_solve_wit_10 : dfs2_partial_solve_wit_10.
Axiom proof_of_dfs2_partial_solve_wit_11 : dfs2_partial_solve_wit_11.
Axiom proof_of_dfs2_partial_solve_wit_12 : dfs2_partial_solve_wit_12.
Axiom proof_of_dfs2_partial_solve_wit_13_pure : dfs2_partial_solve_wit_13_pure.
Axiom proof_of_dfs2_partial_solve_wit_13 : dfs2_partial_solve_wit_13.
Axiom proof_of_dfs2_low_level_spec_entail_bind_spec : dfs2_low_level_spec_entail_bind_spec.
Axiom proof_of_dfs2_low_level_spec_entail_phase2_spec : dfs2_low_level_spec_entail_phase2_spec.
Axiom proof_of_dfs2_low_level_spec_entail_high_level_spec : dfs2_low_level_spec_entail_high_level_spec.

End VC_Correct.
