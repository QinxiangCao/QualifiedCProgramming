From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Export dfs2_h_program.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_lib.
Module Export ProgramPredicates := dfs2_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module dfs2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
Definition dfs2_low_level_spec_entail_bind_spec {CEnv : CNotation.CEnv} :=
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

Definition dfs2_low_level_spec_entail_high_level_spec {CEnv : CNotation.CEnv} :=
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

Definition dfs2_low_level_spec_entail_phase2_spec {CEnv : CNotation.CEnv} :=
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

End dfs2.
Module Type Spec_Correct.
Parameter proof_of_dfs2_low_level_spec_entail_bind_spec : forall {CEnv : CNotation.CEnv}, @dfs2.dfs2_low_level_spec_entail_bind_spec CEnv.
Parameter proof_of_dfs2_low_level_spec_entail_high_level_spec : forall {CEnv : CNotation.CEnv}, @dfs2.dfs2_low_level_spec_entail_high_level_spec CEnv.
Parameter proof_of_dfs2_low_level_spec_entail_phase2_spec : forall {CEnv : CNotation.CEnv}, @dfs2.dfs2_low_level_spec_entail_phase2_spec CEnv.
End Spec_Correct.
End Specs.

Module FnPtrSpec.
Module dfs2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.bind_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.high_level_spec.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.low_level_spec.
Definition phase2_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.phase2_spec.
End WithCEnv.
End dfs2.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition dfs2_sig : FuncSig := ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype.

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

End NamedFunctionSpecs.
