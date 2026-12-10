From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_lib.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_lib.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import safeexecE_strategy_proof.

Module Specs.
Module kosaraju.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (sid_l: (@list Z)),
HoareFun ([i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as fadj_col), ((_ as fadj_row), (_ as sid)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )))
  (fun '((_ as n), ((_ as fadj_col), ((_ as fadj_row), (_ as sid)))) (_ : unit) =>
  (EX (sid_l_: (@list Z)) ,
  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_l_) (0)) = ((@Znth Z) (v) (sid_l_) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_l_) (0)) = ((@Znth Z) (v) (sid_l_) (0))))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l_ )))
  F.
End kosaraju.
Module transpose.
Definition low_level_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (pos_l: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )))
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) (_ : unit) =>
  (EX (radj_col_l_: (@list Z))  (radj_row_l_: (@list Z))  (pos_l_: (@list Z)) ,
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (pos_l: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )))
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) (_ : unit) =>
  (EX (radj_col_l_: (@list Z))  (radj_row_l_: (@list Z))  (pos_l_: (@list Z)) ,
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )))
  F.
End transpose.
Module free_int_array.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32], void)%ctype
  (fun a =>
  ((IntArray.full a n l )))
  (fun a (_ : unit) =>
  (TT && emp ))
  F.
End free_int_array.
Module malloc_int_array.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (n > 0) ”
  &&  emp))
  (fun n retval =>
  (EX (l: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full retval n l )))
  F.
End malloc_int_array.
Module dfs2.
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
End dfs2.
Module dfs1.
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
End dfs1.
End Specs.

Module FnPtrSpec.
Module kosaraju.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "kosaraju" ) ) Specs.kosaraju.high_level_spec.
End kosaraju.
Module transpose.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "transpose" ) ) Specs.transpose.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "transpose" ) ) Specs.transpose.high_level_spec.
End transpose.
Module free_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End free_int_array.
Module malloc_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End malloc_int_array.
Module dfs2.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.bind_spec.
Definition phase2_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.phase2_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.high_level_spec.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs2" ) ) Specs.dfs2.low_level_spec.
End dfs2.
Module dfs1.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs1" ) ) Specs.dfs1.bind_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs1" ) ) Specs.dfs1.high_level_spec.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs1" ) ) Specs.dfs1.low_level_spec.
End dfs1.
End FnPtrSpec.

(*----- Function transpose -----*)

Definition transpose_safety_wit_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (m: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (0 <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH7 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH9 : (AdjGraphValid g )) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (radj_row_l)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (pos_l)) = n)),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition transpose_safety_wit_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition transpose_safety_wit_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (0) (rr_m)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition transpose_safety_wit_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (0) (rr_m)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_safety_wit_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition transpose_safety_wit_6 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) rr_m )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (((Znth v rr_m 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth v rr_m 0) + 1 )) ”
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) rr_m )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (((Znth v rr_m 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth v rr_m 0) + 1 )) ”
).

Definition transpose_safety_wit_6_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) rr_m )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (((Znth v rr_m 0) + 1 ) <= INT_MAX) ”
.

Definition transpose_safety_wit_6_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) rr_m )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ ((INT_MIN) <= ((Znth v rr_m 0) + 1 )) ”
.

Definition transpose_safety_wit_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) rr_m )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_safety_wit_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition transpose_safety_wit_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_safety_wit_10 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition transpose_safety_wit_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition transpose_safety_wit_12 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full pos n ((@replace_Znth Z) (v) (sum) (pos_m)) )
  **  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (sum) (rr_m)) )
  **  ((( &( "deg" ) )) # Int  |-> (Znth v rr_m 0))
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
|--
  “ ((sum + (Znth v rr_m 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth v rr_m 0) )) ”
.

Definition transpose_safety_wit_13 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full pos n ((@replace_Znth Z) (v) (sum) (pos_m)) )
  **  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (sum) (rr_m)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth v rr_m 0) ))
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition transpose_safety_wit_14 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full pos n ((@replace_Znth Z) (v) (sum) (pos_m)) )
  **  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (sum) (rr_m)) )
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth v rr_m 0) ))
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_safety_wit_15 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  ((( &( "u" ) )) # Int  |->_)
  **  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (n) (sum) (rr_m)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition transpose_safety_wit_16 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u fadj_row_l 0))
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition transpose_safety_wit_17 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  ((( &( "hi" ) )) # Int  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "lo" ) )) # Int  |-> (Znth u fadj_row_l 0))
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_safety_wit_18 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Z) (p) (u) (rc_m)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition transpose_safety_wit_19 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Z) (p) (u) (rc_m)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_safety_wit_20 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full pos n ((@replace_Znth Z) (v) ((p + 1 )) (pos_m)) )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Z) (p) (u) (rc_m)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition transpose_safety_wit_21 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full pos n ((@replace_Znth Z) (v) ((p + 1 )) (pos_m)) )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Z) (p) (u) (rc_m)) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_safety_wit_22 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition transpose_safety_wit_23 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition transpose_entail_wit_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (m: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (0 <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH7 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH9 : (AdjGraphValid g )) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (radj_row_l)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (pos_l)) = n)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
|--
  EX (rr_m: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (rr_m) (0)) = 0)) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (0 <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH7 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH9 : (AdjGraphValid g )) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (radj_row_l)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (pos_l)) = n)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (radj_row_l) (0)) = 0)) ”
  &&  emp
).

Definition transpose_entail_wit_1_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (0 <= m)) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (m <= 2147483646)) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH7 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH9 : (AdjGraphValid g )) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (radj_row_l)) = (n + 1 ))) (PreH13 : (((@Zlength Z) (pos_l)) = n)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (radj_row_l) (0)) = 0))
.

Definition transpose_entail_wit_2 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (0) (rr_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  EX (rr_m_2: (@list Z)) ,
  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m_2)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (v + 1 ))) -> (((@Znth Z) (k) (rr_m_2) (0)) = 0)) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_l )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (v + 1 ))) -> (((@Znth Z) (k) (((@replace_Znth Z) (v) (0) (rr_m))) (0)) = 0)) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) (0) (rr_m)))) = (n + 1 )) ”
  &&  emp
).

Definition transpose_entail_wit_2_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  forall (k : Z), (((0 <= k) /\ (k < (v + 1 ))) -> (((@Znth Z) (k) (((@replace_Znth Z) (v) (0) (rr_m))) (0)) = 0))
.

Definition transpose_entail_wit_2_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (((@Zlength Z) (((@replace_Znth Z) (v) (0) (rr_m)))) = (n + 1 ))
.

Definition transpose_entail_wit_3 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  EX (rr_m_2: (@list Z)) ,
  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m_2)) = (n + 1 )) ”
  &&  “ (transpose_count_ready n 0 rr_m_2 ) ”
  &&  “ (transpose_count_values n 0 fadj_col_l rr_m_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m_2) (0))) /\ (((@Znth Z) (k) (rr_m_2) (0)) <= 0))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_l )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= 0))) ”
  &&  “ (transpose_count_values n 0 fadj_col_l rr_m ) ”
  &&  “ (transpose_count_ready n 0 rr_m ) ”
  &&  emp
).

Definition transpose_entail_wit_3_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= 0)))
.

Definition transpose_entail_wit_3_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (transpose_count_values n 0 fadj_col_l rr_m )
.

Definition transpose_entail_wit_3_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (transpose_count_ready n 0 rr_m )
.

Definition transpose_entail_wit_4 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= m) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= (Znth j fadj_col_l 0)) ”
  &&  “ ((Znth j fadj_col_l 0) < n) ”
  &&  “ ((Znth j fadj_col_l 0) = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ (transpose_count_ready n j rr_m ) ”
  &&  “ (transpose_count_values n j fadj_col_l rr_m ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  TT && emp 
|--
  “ ((Znth j fadj_col_l 0) < n) ”
  &&  “ (0 <= (Znth j fadj_col_l 0)) ”
  &&  emp
).

Definition transpose_entail_wit_4_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  ((Znth j fadj_col_l 0) < n)
.

Definition transpose_entail_wit_4_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (0 <= (Znth j fadj_col_l 0))
.

Definition transpose_entail_wit_5 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  EX (rr_m_2: (@list Z)) ,
  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m_2)) = (n + 1 )) ”
  &&  “ (transpose_count_ready n (j + 1 ) rr_m_2 ) ”
  &&  “ (transpose_count_values n (j + 1 ) fadj_col_l rr_m_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m_2) (0))) /\ (((@Znth Z) (k) (rr_m_2) (0)) <= (j + 1 )))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_l )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m))) (0))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m))) (0)) <= (j + 1 )))) ”
  &&  “ (transpose_count_values n (j + 1 ) fadj_col_l ((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)) ) ”
  &&  “ (transpose_count_ready n (j + 1 ) ((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)))) = (n + 1 )) ”
  &&  emp
).

Definition transpose_entail_wit_5_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m))) (0))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m))) (0)) <= (j + 1 ))))
.

Definition transpose_entail_wit_5_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (transpose_count_values n (j + 1 ) fadj_col_l ((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)) )
.

Definition transpose_entail_wit_5_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (transpose_count_ready n (j + 1 ) ((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)) )
.

Definition transpose_entail_wit_5_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (((@Zlength Z) (((@replace_Znth Z) (v) (((Znth v rr_m 0) + 1 )) (rr_m)))) = (n + 1 ))
.

Definition transpose_entail_wit_6 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  EX (rr_m_2: (@list Z))  (pos_m: (@list Z))  (cnt_m: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (transpose_prefix_inv n m 0 0 rr_m_2 cnt_m ) ”
  &&  “ (transpose_count_values n m fadj_col_l cnt_m ) ”
  &&  “ (transpose_prefix_offsets n 0 rr_m_2 pos_m cnt_m ) ”
  &&  “ (((@Zlength Z) (rr_m_2)) = (n + 1 )) ”
  &&  “ ((0 < 0) -> ((csr_lo (0) (rr_m_2)) = 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ ((0 < n) -> ((0 + ((@Znth Z) (0) (rr_m_2) (0)) ) <= m)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m_2) (0))) /\ (((@Znth Z) (k) (rr_m_2) (0)) <= m))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  TT && emp 
|--
  EX (cnt_m: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= (adj_verts (g))) ”
  &&  “ (transpose_prefix_inv (adj_verts (g)) (m_of (fadj_row_l)) 0 0 rr_m cnt_m ) ”
  &&  “ (transpose_count_values (adj_verts (g)) (m_of (fadj_row_l)) fadj_col_l cnt_m ) ”
  &&  “ (transpose_prefix_offsets (adj_verts (g)) 0 rr_m pos_l cnt_m ) ”
  &&  “ ((0 < 0) -> ((csr_lo (0) (rr_m)) = 0)) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 < (adj_verts (g))) -> ((0 + ((@Znth Z) (0) (rr_m) (0)) ) <= (m_of (fadj_row_l)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (adj_verts (g)))) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= (m_of (fadj_row_l))))) ”
  &&  emp
).

Definition transpose_entail_wit_7 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full pos n ((@replace_Znth Z) (v) (sum) (pos_m)) )
  **  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (sum) (rr_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
|--
  EX (rr_m_2: (@list Z))  (pos_m_2: (@list Z))  (cnt_m_2: (@list Z)) ,
  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ (transpose_prefix_inv n m (v + 1 ) (sum + (Znth v rr_m 0) ) rr_m_2 cnt_m_2 ) ”
  &&  “ (transpose_count_values n m fadj_col_l cnt_m_2 ) ”
  &&  “ (transpose_prefix_offsets n (v + 1 ) rr_m_2 pos_m_2 cnt_m_2 ) ”
  &&  “ (((@Zlength Z) (rr_m_2)) = (n + 1 )) ”
  &&  “ ((0 < (v + 1 )) -> ((csr_lo (0) (rr_m_2)) = 0)) ”
  &&  “ (0 <= (sum + (Znth v rr_m 0) )) ”
  &&  “ ((sum + (Znth v rr_m 0) ) <= m) ”
  &&  “ (((v + 1 ) < n) -> (((sum + (Znth v rr_m 0) ) + ((@Znth Z) ((v + 1 )) (rr_m_2) (0)) ) <= m)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m_2) (0))) /\ (((@Znth Z) (k) (rr_m_2) (0)) <= m))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  TT && emp 
|--
  EX (cnt_m_2: (@list Z)) ,
  “ (0 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (adj_verts (g))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) (sum) (pos_m)))) = (adj_verts (g))) ”
  &&  “ (transpose_prefix_inv (adj_verts (g)) (m_of (fadj_row_l)) (v + 1 ) (sum + (Znth v rr_m 0) ) ((@replace_Znth Z) (v) (sum) (rr_m)) cnt_m_2 ) ”
  &&  “ (transpose_count_values (adj_verts (g)) (m_of (fadj_row_l)) fadj_col_l cnt_m_2 ) ”
  &&  “ (transpose_prefix_offsets (adj_verts (g)) (v + 1 ) ((@replace_Znth Z) (v) (sum) (rr_m)) ((@replace_Znth Z) (v) (sum) (pos_m)) cnt_m_2 ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) (sum) (rr_m)))) = ((adj_verts (g)) + 1 )) ”
  &&  “ ((0 < (v + 1 )) -> ((csr_lo (0) (((@replace_Znth Z) (v) (sum) (rr_m)))) = 0)) ”
  &&  “ (0 <= (sum + (Znth v rr_m 0) )) ”
  &&  “ ((sum + (Znth v rr_m 0) ) <= (m_of (fadj_row_l))) ”
  &&  “ (((v + 1 ) < (adj_verts (g))) -> (((sum + (Znth v rr_m 0) ) + ((@Znth Z) ((v + 1 )) (((@replace_Znth Z) (v) (sum) (rr_m))) (0)) ) <= (m_of (fadj_row_l)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (adj_verts (g)))) -> ((0 <= ((@Znth Z) (k) (((@replace_Znth Z) (v) (sum) (rr_m))) (0))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (v) (sum) (rr_m))) (0)) <= (m_of (fadj_row_l))))) ”
  &&  emp
).

Definition transpose_entail_wit_8 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (n) (sum) (rr_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_m )
|--
  EX (rc_m: (@list Z))  (rr_m_2: (@list Z))  (pos_m_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ (((@Zlength Z) (rr_m_2)) = (n + 1 )) ”
  &&  “ ((csr_lo (0) (rr_m_2)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (transpose_scatter_inv n m (csr_lo (0) (fadj_row_l)) fadj_col_l rr_m_2 pos_m_2 ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m_2 ) ”
  &&  “ (transpose_scatter_contents g n (csr_lo (0) (fadj_row_l)) fadj_row_l fadj_col_l rr_m_2 rc_m ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  TT && emp 
|--
  “ (transpose_scatter_contents g n 0 fadj_row_l fadj_col_l ((@replace_Znth Z) (n) (sum) (rr_m)) radj_col_l ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l ((@replace_Znth Z) (n) (sum) (rr_m)) ) ”
  &&  “ (transpose_scatter_inv n m 0 fadj_col_l ((@replace_Znth Z) (n) (sum) (rr_m)) pos_m ) ”
  &&  “ ((csr_lo (0) (((@replace_Znth Z) (n) (sum) (rr_m)))) = 0) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (n) (sum) (rr_m)))) = (n + 1 )) ”
  &&  “ (sum = m) ”
  &&  emp
).

Definition transpose_entail_wit_8_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (transpose_scatter_contents g n 0 fadj_row_l fadj_col_l ((@replace_Znth Z) (n) (sum) (rr_m)) radj_col_l )
.

Definition transpose_entail_wit_8_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (transpose_scatter_rows n m fadj_col_l ((@replace_Znth Z) (n) (sum) (rr_m)) )
.

Definition transpose_entail_wit_8_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (transpose_scatter_inv n m 0 fadj_col_l ((@replace_Znth Z) (n) (sum) (rr_m)) pos_m )
.

Definition transpose_entail_wit_8_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  ((csr_lo (0) (((@replace_Znth Z) (n) (sum) (rr_m)))) = 0)
.

Definition transpose_entail_wit_8_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (((@Zlength Z) (((@replace_Znth Z) (n) (sum) (rr_m)))) = (n + 1 ))
.

Definition transpose_entail_wit_8_split_goal_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (sum = m)
.

Definition transpose_entail_wit_9 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  EX (rc_m_2: (@list Z))  (rr_m_2: (@list Z))  (pos_m_2: (@list Z)) ,
  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m_2)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ ((csr_lo (0) (rr_m_2)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ ((Znth u fadj_row_l 0) = (csr_lo (u) (fadj_row_l))) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= (Znth u fadj_row_l 0)) ”
  &&  “ ((Znth u fadj_row_l 0) <= (Znth u fadj_row_l 0)) ”
  &&  “ ((Znth u fadj_row_l 0) <= (Znth (u + 1 ) fadj_row_l 0)) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m (Znth u fadj_row_l 0) fadj_col_l rr_m_2 pos_m_2 ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m_2 ) ”
  &&  “ (transpose_scatter_contents g n (Znth u fadj_row_l 0) fadj_row_l fadj_col_l rr_m_2 rc_m_2 ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2 )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  TT && emp 
|--
  “ (transpose_scatter_contents g n (Znth u fadj_row_l 0) fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  “ (transpose_scatter_inv n m (Znth u fadj_row_l 0) fadj_col_l rr_m pos_m ) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) <= m) ”
  &&  “ ((Znth u fadj_row_l 0) <= (Znth (u + 1 ) fadj_row_l 0)) ”
  &&  “ (0 <= (Znth u fadj_row_l 0)) ”
  &&  “ ((Znth (u + 1 ) fadj_row_l 0) = (csr_hi (u) (fadj_row_l))) ”
  &&  “ ((Znth u fadj_row_l 0) = (csr_lo (u) (fadj_row_l))) ”
  &&  emp
).

Definition transpose_entail_wit_9_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (transpose_scatter_contents g n (Znth u fadj_row_l 0) fadj_row_l fadj_col_l rr_m rc_m )
.

Definition transpose_entail_wit_9_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (transpose_scatter_inv n m (Znth u fadj_row_l 0) fadj_col_l rr_m pos_m )
.

Definition transpose_entail_wit_9_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  ((Znth (u + 1 ) fadj_row_l 0) <= m)
.

Definition transpose_entail_wit_9_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  ((Znth u fadj_row_l 0) <= (Znth (u + 1 ) fadj_row_l 0))
.

Definition transpose_entail_wit_9_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (0 <= (Znth u fadj_row_l 0))
.

Definition transpose_entail_wit_9_split_goal_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  ((Znth (u + 1 ) fadj_row_l 0) = (csr_hi (u) (fadj_row_l)))
.

Definition transpose_entail_wit_9_split_goal_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  ((Znth u fadj_row_l 0) = (csr_lo (u) (fadj_row_l)))
.

Definition transpose_entail_wit_10 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  EX (rc_m_2: (@list Z))  (rr_m_2: (@list Z))  (pos_m_2: (@list Z)) ,
  “ (0 <= j) ”
  &&  “ (j < hi) ”
  &&  “ (0 <= (Znth j fadj_col_l 0)) ”
  &&  “ ((Znth j fadj_col_l 0) < n) ”
  &&  “ ((Znth j fadj_col_l 0) = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m_2)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ ((csr_lo (0) (rr_m_2)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (lo = (csr_lo (u) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m j fadj_col_l rr_m_2 pos_m_2 ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m_2 ) ”
  &&  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m_2 rc_m_2 ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2 )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  TT && emp 
|--
  “ ((Znth j fadj_col_l 0) < n) ”
  &&  “ (0 <= (Znth j fadj_col_l 0)) ”
  &&  emp
).

Definition transpose_entail_wit_10_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  ((Znth j fadj_col_l 0) < n)
.

Definition transpose_entail_wit_10_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (0 <= (Znth j fadj_col_l 0))
.

Definition transpose_entail_wit_11 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH6 : (0 <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Z) (radj_col_l)) = m)) (PreH16 : (((@Zlength Z) (pos_m)) = n)) (PreH17 : ((csr_lo (0) (rr_m)) = 0)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH21 : (AdjGraphValid g )) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full pos n pos_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
|--
  EX (rc_m_2: (@list Z))  (rr_m_2: (@list Z))  (pos_m_2: (@list Z)) ,
  “ (0 <= j) ”
  &&  “ (j < hi) ”
  &&  “ (0 <= (Znth v pos_m 0)) ”
  &&  “ ((Znth v pos_m 0) < (m_of (fadj_row_l))) ”
  &&  “ ((Znth v pos_m 0) = ((@Znth Z) (v) (pos_m_2) (0))) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m_2)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ ((csr_lo (0) (rr_m_2)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (lo = (csr_lo (u) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m j fadj_col_l rr_m_2 pos_m_2 ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m_2 ) ”
  &&  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m_2 rc_m_2 ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2 )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH6 : (0 <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Z) (radj_col_l)) = m)) (PreH16 : (((@Zlength Z) (pos_m)) = n)) (PreH17 : ((csr_lo (0) (rr_m)) = 0)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH21 : (AdjGraphValid g )) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  TT && emp 
|--
  “ ((Znth v pos_m 0) < m) ”
  &&  “ (0 <= (Znth v pos_m 0)) ”
  &&  emp
).

Definition transpose_entail_wit_11_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH6 : (0 <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Z) (radj_col_l)) = m)) (PreH16 : (((@Zlength Z) (pos_m)) = n)) (PreH17 : ((csr_lo (0) (rr_m)) = 0)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH21 : (AdjGraphValid g )) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  ((Znth v pos_m 0) < m)
.

Definition transpose_entail_wit_11_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH6 : (0 <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Z) (radj_col_l)) = m)) (PreH16 : (((@Zlength Z) (pos_m)) = n)) (PreH17 : ((csr_lo (0) (rr_m)) = 0)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH21 : (AdjGraphValid g )) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (0 <= (Znth v pos_m 0))
.

Definition transpose_entail_wit_12 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full pos n ((@replace_Znth Z) (v) ((p + 1 )) (pos_m)) )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Z) (p) (u) (rc_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
|--
  EX (rc_m_2: (@list Z))  (rr_m_2: (@list Z))  (pos_m_2: (@list Z)) ,
  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m_2)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ ((csr_lo (0) (rr_m_2)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ (lo = (csr_lo (u) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m (j + 1 ) fadj_col_l rr_m_2 pos_m_2 ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m_2 ) ”
  &&  “ (transpose_scatter_contents g n (j + 1 ) fadj_row_l fadj_col_l rr_m_2 rc_m_2 ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2 )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  TT && emp 
|--
  “ (transpose_scatter_contents g n (j + 1 ) fadj_row_l fadj_col_l rr_m ((@replace_Znth Z) (p) (u) (rc_m)) ) ”
  &&  “ (transpose_scatter_inv n m (j + 1 ) fadj_col_l rr_m ((@replace_Znth Z) (v) ((p + 1 )) (pos_m)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) ((p + 1 )) (pos_m)))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (v) ((p + 1 )) (pos_m)))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (p) (u) (rc_m)))) = m) ”
  &&  emp
).

Definition transpose_entail_wit_12_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (transpose_scatter_contents g n (j + 1 ) fadj_row_l fadj_col_l rr_m ((@replace_Znth Z) (p) (u) (rc_m)) )
.

Definition transpose_entail_wit_12_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (transpose_scatter_inv n m (j + 1 ) fadj_col_l rr_m ((@replace_Znth Z) (v) ((p + 1 )) (pos_m)) )
.

Definition transpose_entail_wit_12_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (((@Zlength Z) (((@replace_Znth Z) (v) ((p + 1 )) (pos_m)))) = n)
.

Definition transpose_entail_wit_12_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (((@Zlength Z) (((@replace_Znth Z) (v) ((p + 1 )) (pos_m)))) = n)
.

Definition transpose_entail_wit_12_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (((@Zlength Z) (((@replace_Znth Z) (p) (u) (rc_m)))) = m)
.

Definition transpose_entail_wit_13 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  EX (rc_m_2: (@list Z))  (rr_m_2: (@list Z))  (pos_m_2: (@list Z)) ,
  “ (0 <= (u + 1 )) ”
  &&  “ ((u + 1 ) <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m_2)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m_2)) = n) ”
  &&  “ (((@Zlength Z) (rr_m_2)) = (n + 1 )) ”
  &&  “ ((csr_lo (0) (rr_m_2)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (transpose_scatter_inv n m (csr_lo ((u + 1 )) (fadj_row_l)) fadj_col_l rr_m_2 pos_m_2 ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m_2 ) ”
  &&  “ (transpose_scatter_contents g n (csr_lo ((u + 1 )) (fadj_row_l)) fadj_row_l fadj_col_l rr_m_2 rc_m_2 ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m_2 )
  **  (IntArray.full radj_row (n + 1 ) rr_m_2 )
  **  (IntArray.full pos n pos_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  TT && emp 
|--
  “ (transpose_scatter_contents g n (csr_lo ((u + 1 )) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  “ (transpose_scatter_inv n m (csr_lo ((u + 1 )) (fadj_row_l)) fadj_col_l rr_m pos_m ) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  emp
).

Definition transpose_entail_wit_13_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (transpose_scatter_contents g n (csr_lo ((u + 1 )) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )
.

Definition transpose_entail_wit_13_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (transpose_scatter_inv n m (csr_lo ((u + 1 )) (fadj_row_l)) fadj_col_l rr_m pos_m )
.

Definition transpose_entail_wit_13_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j >= hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (((@Zlength Z) (rr_m)) = (n + 1 ))
.

Definition transpose_return_wit_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u >= n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  EX (radj_col_l_: (@list Z))  (radj_row_l_: (@list Z))  (pos_l_: (@list Z)) ,
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u >= n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  TT && emp 
|--
  “ (transpose_spec g fadj_col_l fadj_row_l rc_m rr_m n ) ”
  &&  emp
).

Definition transpose_return_wit_1_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u >= n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (transpose_spec g fadj_col_l fadj_row_l rc_m rr_m n )
.

Definition transpose_partial_solve_wit_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (v: Z) (m: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (v < n) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < v)) -> (((@Znth Z) (k) (rr_m) (0)) = 0)) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i radj_row v 0 (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
.

Definition transpose_partial_solve_wit_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z)  (PreH1 : (j < m)) (PreH2 : (0 <= m)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (0 <= j)) (PreH5 : (j <= m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_l)) = n)) (PreH16 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH17 : (transpose_count_ready n j rr_m )) (PreH18 : (transpose_count_values n j fadj_col_l rr_m )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (j < m) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ (transpose_count_ready n j rr_m ) ”
  &&  “ (transpose_count_values n j fadj_col_l rr_m ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j))) ”
  &&  (((fadj_col + (j * sizeof(INT)))) # Int  |-> (Znth j fadj_col_l 0))
  **  (IntArray.missing_i fadj_col j 0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
.

Definition transpose_partial_solve_wit_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= m) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ (transpose_count_ready n j rr_m ) ”
  &&  “ (transpose_count_values n j fadj_col_l rr_m ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int  |-> (Znth v rr_m 0))
  **  (IntArray.missing_i radj_row v 0 (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
.

Definition transpose_partial_solve_wit_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (m: Z) (j: Z) (v: Z)  (PreH1 : (0 <= m)) (PreH2 : (0 <= j)) (PreH3 : (j < (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (fadj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= v)) (PreH8 : (v < n)) (PreH9 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH10 : (m <= 2147483646)) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH14 : (AdjGraphValid g )) (PreH15 : ((adj_verts (g)) = n)) (PreH16 : (((@Zlength Z) (radj_col_l)) = m)) (PreH17 : (((@Zlength Z) (pos_l)) = n)) (PreH18 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH19 : (transpose_count_ready n j rr_m )) (PreH20 : (transpose_count_values n j fadj_col_l rr_m )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j)))),
  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
|--
  “ (0 <= m) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ (transpose_count_ready n j rr_m ) ”
  &&  “ (transpose_count_values n j fadj_col_l rr_m ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= j))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i radj_row v 0 (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_l )
.

Definition transpose_partial_solve_wit_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (v < n) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (transpose_prefix_inv n m v sum rr_m cnt_m ) ”
  &&  “ (transpose_count_values n m fadj_col_l cnt_m ) ”
  &&  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m ) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ ((0 < v) -> ((csr_lo (0) (rr_m)) = 0)) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= m) ”
  &&  “ ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int  |-> (Znth v rr_m 0))
  **  (IntArray.missing_i radj_row v 0 (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_m )
.

Definition transpose_partial_solve_wit_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_m )
|--
  “ (v < n) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (transpose_prefix_inv n m v sum rr_m cnt_m ) ”
  &&  “ (transpose_count_values n m fadj_col_l cnt_m ) ”
  &&  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m ) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ ((0 < v) -> ((csr_lo (0) (rr_m)) = 0)) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= m) ”
  &&  “ ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m))) ”
  &&  (((radj_row + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i radj_row v 0 (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_m )
.

Definition transpose_partial_solve_wit_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v < n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (sum) (rr_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_m )
|--
  “ (v < n) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (transpose_prefix_inv n m v sum rr_m cnt_m ) ”
  &&  “ (transpose_count_values n m fadj_col_l cnt_m ) ”
  &&  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m ) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ ((0 < v) -> ((csr_lo (0) (rr_m)) = 0)) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= m) ”
  &&  “ ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m))) ”
  &&  (((pos + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos v 0 n pos_m )
  **  (IntArray.full radj_row (n + 1 ) ((@replace_Znth Z) (v) (sum) (rr_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
.

Definition transpose_partial_solve_wit_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rr_m: (@list Z)) (pos_m: (@list Z)) (cnt_m: (@list Z)) (v: Z) (m: Z) (sum: Z)  (PreH1 : (v >= n)) (PreH2 : (0 <= v)) (PreH3 : (v <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (((@Zlength Z) (radj_col_l)) = m)) (PreH15 : (((@Zlength Z) (pos_m)) = n)) (PreH16 : (transpose_prefix_inv n m v sum rr_m cnt_m )) (PreH17 : (transpose_count_values n m fadj_col_l cnt_m )) (PreH18 : (transpose_prefix_offsets n v rr_m pos_m cnt_m )) (PreH19 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH20 : ((0 < v) -> ((csr_lo (0) (rr_m)) = 0))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= m)) (PreH23 : ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m)))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (v >= n) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (transpose_prefix_inv n m v sum rr_m cnt_m ) ”
  &&  “ (transpose_count_values n m fadj_col_l cnt_m ) ”
  &&  “ (transpose_prefix_offsets n v rr_m pos_m cnt_m ) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ ((0 < v) -> ((csr_lo (0) (rr_m)) = 0)) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= m) ”
  &&  “ ((v < n) -> ((sum + ((@Znth Z) (v) (rr_m) (0)) ) <= m)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= ((@Znth Z) (k) (rr_m) (0))) /\ (((@Znth Z) (k) (rr_m) (0)) <= m))) ”
  &&  (((radj_row + (n * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i radj_row n 0 (n + 1 ) rr_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full pos n pos_m )
.

Definition transpose_partial_solve_wit_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (u < n) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ ((csr_lo (0) (rr_m)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m ) ”
  &&  “ (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  (((fadj_row + (u * sizeof(INT)))) # Int  |-> (Znth u fadj_row_l 0))
  **  (IntArray.missing_i fadj_row u 0 (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
.

Definition transpose_partial_solve_wit_10 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z)  (PreH1 : (u < n)) (PreH2 : (0 <= u)) (PreH3 : (u <= n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : (((@Zlength Z) (rr_m)) = (n + 1 ))) (PreH14 : ((csr_lo (0) (rr_m)) = 0)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)) (PreH20 : (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m )) (PreH21 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH22 : (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (u < n) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (((@Zlength Z) (rr_m)) = (n + 1 )) ”
  &&  “ ((csr_lo (0) (rr_m)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (transpose_scatter_inv n m (csr_lo (u) (fadj_row_l)) fadj_col_l rr_m pos_m ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m ) ”
  &&  “ (transpose_scatter_contents g n (csr_lo (u) (fadj_row_l)) fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  (((fadj_row + ((u + 1 ) * sizeof(INT)))) # Int  |-> (Znth (u + 1 ) fadj_row_l 0))
  **  (IntArray.missing_i fadj_row (u + 1 ) 0 (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
.

Definition transpose_partial_solve_wit_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (u: Z) (m: Z) (sum: Z) (lo: Z) (hi: Z) (j: Z)  (PreH1 : (j < hi)) (PreH2 : (0 <= u)) (PreH3 : (u < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= m)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m <= 2147483646)) (PreH9 : (sum = m)) (PreH10 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH11 : (((@Zlength Z) (radj_col_l)) = m)) (PreH12 : (((@Zlength Z) (pos_m)) = n)) (PreH13 : ((csr_lo (0) (rr_m)) = 0)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (((@Zlength Z) (radj_col_l)) = m)) (PreH20 : (((@Zlength Z) (pos_m)) = n)) (PreH21 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH22 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH23 : (0 <= lo)) (PreH24 : (lo <= j)) (PreH25 : (j <= hi)) (PreH26 : (hi <= (m_of (fadj_row_l)))) (PreH27 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH28 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH29 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (j < hi) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ ((csr_lo (0) (rr_m)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ (lo = (csr_lo (u) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m ) ”
  &&  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  (((fadj_col + (j * sizeof(INT)))) # Int  |-> (Znth j fadj_col_l 0))
  **  (IntArray.missing_i fadj_col j 0 (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
.

Definition transpose_partial_solve_wit_12 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= v)) (PreH4 : (v < n)) (PreH5 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH6 : (0 <= u)) (PreH7 : (u < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= m)) (PreH11 : (m = (m_of (fadj_row_l)))) (PreH12 : (m <= 2147483646)) (PreH13 : (sum = m)) (PreH14 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH15 : (((@Zlength Z) (radj_col_l)) = m)) (PreH16 : (((@Zlength Z) (pos_m)) = n)) (PreH17 : ((csr_lo (0) (rr_m)) = 0)) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH21 : (AdjGraphValid g )) (PreH22 : ((adj_verts (g)) = n)) (PreH23 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH24 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= j)) (PreH27 : (j <= hi)) (PreH28 : (hi <= (m_of (fadj_row_l)))) (PreH29 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH30 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH31 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (0 <= j) ”
  &&  “ (j < hi) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ ((csr_lo (0) (rr_m)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (lo = (csr_lo (u) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m ) ”
  &&  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  (((pos + (v * sizeof(INT)))) # Int  |-> (Znth v pos_m 0))
  **  (IntArray.missing_i pos v 0 n pos_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
.

Definition transpose_partial_solve_wit_13 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (0 <= j) ”
  &&  “ (j < hi) ”
  &&  “ (0 <= p) ”
  &&  “ (p < (m_of (fadj_row_l))) ”
  &&  “ (p = ((@Znth Z) (v) (pos_m) (0))) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ ((csr_lo (0) (rr_m)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (lo = (csr_lo (u) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m ) ”
  &&  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  (((radj_col + (p * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i radj_col p 0 (m_of (fadj_row_l)) rc_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
.

Definition transpose_partial_solve_wit_14 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (rc_m: (@list Z)) (rr_m: (@list Z)) (pos_m: (@list Z)) (j: Z) (hi: Z) (p: Z) (v: Z) (u: Z) (m: Z) (sum: Z) (lo: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < hi)) (PreH3 : (0 <= p)) (PreH4 : (p < (m_of (fadj_row_l)))) (PreH5 : (p = ((@Znth Z) (v) (pos_m) (0)))) (PreH6 : (0 <= v)) (PreH7 : (v < n)) (PreH8 : (v = ((@Znth Z) (j) (fadj_col_l) (0)))) (PreH9 : (0 <= u)) (PreH10 : (u < n)) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= m)) (PreH14 : (m = (m_of (fadj_row_l)))) (PreH15 : (m <= 2147483646)) (PreH16 : (sum = m)) (PreH17 : (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l)))) (PreH18 : (((@Zlength Z) (radj_col_l)) = m)) (PreH19 : (((@Zlength Z) (pos_m)) = n)) (PreH20 : ((csr_lo (0) (rr_m)) = 0)) (PreH21 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH22 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH23 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH24 : (AdjGraphValid g )) (PreH25 : ((adj_verts (g)) = n)) (PreH26 : (lo = (csr_lo (u) (fadj_row_l)))) (PreH27 : (hi = (csr_hi (u) (fadj_row_l)))) (PreH28 : (0 <= lo)) (PreH29 : (lo <= j)) (PreH30 : (j <= hi)) (PreH31 : (hi <= (m_of (fadj_row_l)))) (PreH32 : (transpose_scatter_inv n m j fadj_col_l rr_m pos_m )) (PreH33 : (transpose_scatter_rows n m fadj_col_l rr_m )) (PreH34 : (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m )),
  (IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Z) (p) (u) (rc_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
  **  (IntArray.full pos n pos_m )
|--
  “ (0 <= j) ”
  &&  “ (j < hi) ”
  &&  “ (0 <= p) ”
  &&  “ (p < (m_of (fadj_row_l))) ”
  &&  “ (p = ((@Znth Z) (v) (pos_m) (0))) ”
  &&  “ (0 <= v) ”
  &&  “ (v < n) ”
  &&  “ (v = ((@Znth Z) (j) (fadj_col_l) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (sum = m) ”
  &&  “ (((@Zlength Z) (rc_m)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (pos_m)) = n) ”
  &&  “ ((csr_lo (0) (rr_m)) = 0) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (lo = (csr_lo (u) (fadj_row_l))) ”
  &&  “ (hi = (csr_hi (u) (fadj_row_l))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= j) ”
  &&  “ (j <= hi) ”
  &&  “ (hi <= (m_of (fadj_row_l))) ”
  &&  “ (transpose_scatter_inv n m j fadj_col_l rr_m pos_m ) ”
  &&  “ (transpose_scatter_rows n m fadj_col_l rr_m ) ”
  &&  “ (transpose_scatter_contents g n j fadj_row_l fadj_col_l rr_m rc_m ) ”
  &&  (((pos + (v * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos v 0 n pos_m )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) ((@replace_Znth Z) (p) (u) (rc_m)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_row (n + 1 ) rr_m )
.

(*----- Function kosaraju -----*)

Definition kosaraju_safety_wit_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH7 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH8 : ((adj_verts (g)) = n)) (PreH9 : ((m_of (fadj_row_l)) > 0)),
  ((( &( "radj_row" ) )) # Ptr  |->_)
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> retval)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth n fadj_row_l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition kosaraju_safety_wit_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH7 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH8 : ((adj_verts (g)) = n)) (PreH9 : ((m_of (fadj_row_l)) > 0)),
  ((( &( "radj_row" ) )) # Ptr  |->_)
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> retval)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth n fadj_row_l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_safety_wit_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z)) (retval_2: Z) (l_2: (@list Z)) (retval_3: Z) (l_3: (@list Z)) (retval_4: Z) (l_4: (@list Z)) (retval_5: Z) (l_5: (@list Z)) (retval_6: Z) (l_6: (@list Z))  (PreH1 : (((@Zlength Z) (l_6)) = n)) (PreH2 : (((@Zlength Z) (l_5)) = n)) (PreH3 : (((@Zlength Z) (l_4)) = n)) (PreH4 : (((@Zlength Z) (l_3)) = n)) (PreH5 : (((@Zlength Z) (l_2)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH7 : (1 <= n)) (PreH8 : (n <= 2147483646)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : ((m_of (fadj_row_l)) > 0)),
  ((( &( "timer" ) )) # Int  |->_)
  **  (IntArray.full retval_6 n l_6 )
  **  ((( &( "vis2" ) )) # Ptr  |-> retval_6)
  **  (IntArray.full retval_5 n l_5 )
  **  ((( &( "fin" ) )) # Ptr  |-> retval_5)
  **  (IntArray.full retval_4 n l_4 )
  **  ((( &( "vis1" ) )) # Ptr  |-> retval_4)
  **  (IntArray.full retval_3 n l_3 )
  **  ((( &( "pos" ) )) # Ptr  |-> retval_3)
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> retval_2)
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> retval)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth n fadj_row_l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (vis1_l0: (@list Z)) (fin_l0: (@list Z)) (vis2_l0: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_l0)) = n)) (PreH7 : (((@Zlength Z) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Z) (radj_row_l0)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pos_l0)) = n)) (PreH10 : (((@Zlength Z) (vis1_l0)) = n)) (PreH11 : (((@Zlength Z) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "u" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_l0 )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_l0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col m radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vm )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vm2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full vis1 n ((@replace_Znth Z) (u) (0) (vm)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col m radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vm2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full vis2 n ((@replace_Znth Z) (u) (0) (vm2)) )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (0) (vm)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col m radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition kosaraju_safety_wit_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full vis2 n ((@replace_Znth Z) (u) (0) (vm2)) )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (0) (vm)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col m radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_safety_wit_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z) (radj_col_l_: (@list Z)) (radj_row_l_: (@list Z)) (pos_l_: (@list Z))  (PreH1 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n )) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (timer = 0)) (PreH6 : (((@Zlength Z) (sid_l)) = n)) (PreH7 : (((@Zlength Z) (vis1_zero)) = n)) (PreH8 : (((@Zlength Z) (vis2_zero)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "u" ) )) # Int  |->_)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_10 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (vis1_m_: (@list Z)) (fin_m_: (@list Z)) (timer_: Z) (u: Z) (m: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_zero)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1 ) )) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_ )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer_)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m_ )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m_ )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition kosaraju_safety_wit_12 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (vis1_m_: (@list Z)) (fin_m_: (@list Z)) (timer_: Z) (u: Z) (m: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_zero)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1 ) )) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_ )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer_)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m_ )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m_ )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_safety_wit_13 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : ((Znth u vis1_m 0) <> 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition kosaraju_safety_wit_14 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : ((Znth u vis1_m 0) <> 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (IntArray.full vis1 n vis1_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_safety_wit_15 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_16 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (((n - 1 ) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - 1 ) - i )) ”
.

Definition kosaraju_safety_wit_17 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition kosaraju_safety_wit_18 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_safety_wit_19 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full pos n ((@replace_Znth Z) (i) ((Znth ((n - 1 ) - i ) fin_m 0)) (order_l)) )
  **  (IntArray.full fin n fin_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition kosaraju_safety_wit_20 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full pos n ((@replace_Znth Z) (i) ((Znth ((n - 1 ) - i ) fin_m 0)) (order_l)) )
  **  (IntArray.full fin n fin_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_safety_wit_21 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_22 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH10 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full vis2 n vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kosaraju_safety_wit_23 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (sid_m1: (@list Z)) (vis2_m_: (@list Z)) (sid_m_: (@list Z)) (root: Z) (m: Z) (k: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n )) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root )) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_ )) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH8 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (0 <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH18 : (((@Znth Z) (root) (vis2_m) (0)) = 0)) (PreH19 : (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m_ )
  **  (IntArray.full sid n sid_m_ )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition kosaraju_safety_wit_24 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (sid_m1: (@list Z)) (vis2_m_: (@list Z)) (sid_m_: (@list Z)) (root: Z) (m: Z) (k: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n )) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root )) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_ )) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH8 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (0 <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH18 : (((@Znth Z) (root) (vis2_m) (0)) = 0)) (PreH19 : (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1 ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_m_ )
  **  (IntArray.full sid n sid_m_ )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_safety_wit_25 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : ((Znth root vis2_m 0) <> 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full vis2 n vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition kosaraju_safety_wit_26 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : ((Znth root vis2_m 0) <> 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full vis2 n vis2_m )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "timer" ) )) # Int  |-> timer_m)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n order_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kosaraju_entail_wit_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z)) (retval_2: Z) (l_2: (@list Z)) (retval_3: Z) (l_3: (@list Z)) (retval_4: Z) (l_4: (@list Z)) (retval_5: Z) (l_5: (@list Z)) (retval_6: Z) (l_6: (@list Z))  (PreH1 : (((@Zlength Z) (l_6)) = n)) (PreH2 : (((@Zlength Z) (l_5)) = n)) (PreH3 : (((@Zlength Z) (l_4)) = n)) (PreH4 : (((@Zlength Z) (l_3)) = n)) (PreH5 : (((@Zlength Z) (l_2)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH7 : (1 <= n)) (PreH8 : (n <= 2147483646)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full retval_6 n l_6 )
  **  (IntArray.full retval_5 n l_5 )
  **  (IntArray.full retval_4 n l_4 )
  **  (IntArray.full retval_3 n l_3 )
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  EX (radj_col_l0: (@list Z))  (radj_row_l0: (@list Z))  (pos_l0: (@list Z))  (vis1_l0: (@list Z))  (fin_l0: (@list Z))  (vis2_l0: (@list Z)) ,
  “ ((Znth n fadj_row_l 0) = (m_of (fadj_row_l))) ”
  &&  “ (0 = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis2_l0)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l0)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (radj_row_l0)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l0)) = n) ”
  &&  “ (((@Zlength Z) (vis1_l0)) = n) ”
  &&  “ (((@Zlength Z) (fin_l0)) = n) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full retval (m_of (fadj_row_l)) radj_col_l0 )
  **  (IntArray.full retval_2 (n + 1 ) radj_row_l0 )
  **  (IntArray.full retval_3 n pos_l0 )
  **  (IntArray.full retval_4 n vis1_l0 )
  **  (IntArray.full retval_5 n fin_l0 )
  **  (IntArray.full retval_6 n vis2_l0 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (retval: Z) (l: (@list Z)) (l_2: (@list Z)) (l_3: (@list Z)) (l_4: (@list Z)) (l_5: (@list Z)) (l_6: (@list Z))  (PreH1 : (((@Zlength Z) (l_6)) = n)) (PreH2 : (((@Zlength Z) (l_5)) = n)) (PreH3 : (((@Zlength Z) (l_4)) = n)) (PreH4 : (((@Zlength Z) (l_3)) = n)) (PreH5 : (((@Zlength Z) (l_2)) = (n + 1 ))) (PreH6 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH7 : (1 <= n)) (PreH8 : (n <= 2147483646)) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH12 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full retval (Znth n fadj_row_l 0) l )
|--
  EX (radj_col_l0: (@list Z)) ,
  “ ((Znth n fadj_row_l 0) = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (l_6)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l0)) = (m_of (fadj_row_l))) ”
  &&  “ (((@Zlength Z) (l_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (l_3)) = n) ”
  &&  “ (((@Zlength Z) (l_4)) = n) ”
  &&  “ (((@Zlength Z) (l_5)) = n) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full retval (m_of (fadj_row_l)) radj_col_l0 )
).

Definition kosaraju_entail_wit_2 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (vis1_l0: (@list Z)) (fin_l0: (@list Z)) (vis2_l0: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_l0)) = n)) (PreH7 : (((@Zlength Z) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Z) (radj_row_l0)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pos_l0)) = n)) (PreH10 : (((@Zlength Z) (vis1_l0)) = n)) (PreH11 : (((@Zlength Z) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full vis1 n vis1_l0 )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vis2_l0 )
|--
  EX (vm: (@list Z))  (vm2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (timer = 0) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (fin_l0)) = n) ”
  &&  “ (((@Zlength Z) (vm)) = n) ”
  &&  “ (((@Zlength Z) (vm2)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (vm) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (vm2) (0)) = 0)) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full vis1 n vm )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vm2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (vis1_l0: (@list Z)) (fin_l0: (@list Z)) (vis2_l0: (@list Z)) (m: Z) (timer: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_l0)) = n)) (PreH7 : (((@Zlength Z) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Z) (radj_row_l0)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pos_l0)) = n)) (PreH10 : (((@Zlength Z) (vis1_l0)) = n)) (PreH11 : (((@Zlength Z) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (vis2_l0) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (vis1_l0) (0)) = 0)) ”
  &&  emp
).

Definition kosaraju_entail_wit_2_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (vis1_l0: (@list Z)) (fin_l0: (@list Z)) (vis2_l0: (@list Z)) (m: Z) (timer: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_l0)) = n)) (PreH7 : (((@Zlength Z) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Z) (radj_row_l0)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pos_l0)) = n)) (PreH10 : (((@Zlength Z) (vis1_l0)) = n)) (PreH11 : (((@Zlength Z) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (vis2_l0) (0)) = 0))
.

Definition kosaraju_entail_wit_2_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (vis1_l0: (@list Z)) (fin_l0: (@list Z)) (vis2_l0: (@list Z)) (m: Z) (timer: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (timer = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_l0)) = n)) (PreH7 : (((@Zlength Z) (radj_col_l0)) = (m_of (fadj_row_l)))) (PreH8 : (((@Zlength Z) (radj_row_l0)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pos_l0)) = n)) (PreH10 : (((@Zlength Z) (vis1_l0)) = n)) (PreH11 : (((@Zlength Z) (fin_l0)) = n)) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (vis1_l0) (0)) = 0))
.

Definition kosaraju_entail_wit_3 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full vis2 n ((@replace_Znth Z) (u) (0) (vm2)) )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (0) (vm)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full fin n fin_l0 )
|--
  EX (vm_2: (@list Z))  (vm2_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= (u + 1 )) ”
  &&  “ ((u + 1 ) <= n) ”
  &&  “ (timer = 0) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (fin_l0)) = n) ”
  &&  “ (((@Zlength Z) (vm_2)) = n) ”
  &&  “ (((@Zlength Z) (vm2_2)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (u + 1 ))) -> (((@Znth Z) (i) (vm_2) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (u + 1 ))) -> (((@Znth Z) (i) (vm2_2) (0)) = 0)) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full vis1 n vm_2 )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vm2_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < (u + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (u) (0) (vm2))) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (u + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (u) (0) (vm))) (0)) = 0)) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (u) (0) (vm2)))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (u) (0) (vm)))) = n) ”
  &&  emp
).

Definition kosaraju_entail_wit_3_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  forall (i : Z), (((0 <= i) /\ (i < (u + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (u) (0) (vm2))) (0)) = 0))
.

Definition kosaraju_entail_wit_3_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  forall (i : Z), (((0 <= i) /\ (i < (u + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (u) (0) (vm))) (0)) = 0))
.

Definition kosaraju_entail_wit_3_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (u) (0) (vm2)))) = n)
.

Definition kosaraju_entail_wit_3_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (u) (0) (vm)))) = n)
.

Definition kosaraju_entail_wit_4 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full vis1 n vm )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vm2 )
|--
  EX (vis1_zero: (@list Z))  (vis2_zero: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (timer = 0) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_zero)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full vis1 n vis1_zero )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vis2_zero )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (radj_col_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full radj_col m radj_col_l0 )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vm2) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vm) (0)) = 0)) ”
  &&  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
).

Definition kosaraju_entail_wit_4_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (radj_col_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full radj_col m radj_col_l0 )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vm2) (0)) = 0)) ”
.

Definition kosaraju_entail_wit_4_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (radj_col_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full radj_col m radj_col_l0 )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vm) (0)) = 0)) ”
.

Definition kosaraju_entail_wit_4_split_goal_spatial :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (radj_col_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full radj_col m radj_col_l0 )
|--
  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
.

Definition kosaraju_entail_wit_5 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z) (radj_col_l_: (@list Z)) (radj_row_l_: (@list Z)) (pos_l_: (@list Z))  (PreH1 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n )) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (timer = 0)) (PreH6 : (((@Zlength Z) (sid_l)) = n)) (PreH7 : (((@Zlength Z) (vis1_zero)) = n)) (PreH8 : (((@Zlength Z) (vis2_zero)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full vis1 n vis1_zero )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vis2_zero )
|--
  EX (vis1_m: (@list Z))  (fin_m: (@list Z))  (radj_col_l: (@list Z))  (radj_row_l: (@list Z))  (pos_l: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n 0 ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n ) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_col_l_: (@list Z)) (radj_row_l_: (@list Z))  (PreH1 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n )) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (timer = 0)) (PreH6 : (((@Zlength Z) (sid_l)) = n)) (PreH7 : (((@Zlength Z) (vis1_zero)) = n)) (PreH8 : (((@Zlength Z) (vis2_zero)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
|--
  EX (radj_col_l: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_zero)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l_ vis1_zero fin_l0 vis1_zero fin_l0 timer n 0 ) ”
  &&  “ (dfs1_finish_prefix_marked fin_l0 vis1_zero timer n ) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l_ n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l_)) radj_col_l )
).

Definition kosaraju_entail_wit_6 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n ) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer ) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) = 0) ”
  &&  “ (0 <= timer) ”
  &&  “ (timer <= (count_nonzero (vis1_m))) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  TT && emp 
|--
  “ (timer <= (count_nonzero (vis1_m))) ”
  &&  “ (0 <= timer) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) ) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  emp
).

Definition kosaraju_entail_wit_6_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (timer <= (count_nonzero (vis1_m)))
.

Definition kosaraju_entail_wit_6_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (0 <= timer)
.

Definition kosaraju_entail_wit_6_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )
.

Definition kosaraju_entail_wit_6_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )
.

Definition kosaraju_entail_wit_6_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (csr1_faithful g radj_col_l radj_row_l )
.

Definition kosaraju_entail_wit_6_split_goal_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) = 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )
.

Definition kosaraju_entail_wit_7 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 )))) (tt)) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Z) (sid_l)) = n)) (PreH15 : (((@Zlength Z) (vis2_zero)) = n)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH19 : (csr1_faithful g radj_col_l radj_row_l )) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH24 : (0 <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH28 : (0 <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH31 : (AdjGraphValid g )) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH33 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_l_ )
  **  (IntArray.full fin n fin_l_ )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis2 n vis2_zero )
|--
  EX (vis1_m_: (@list Z))  (fin_m_: (@list Z)) ,
  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_v_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_v_ n (u + 1 ) ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_v_ n ) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n ) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_v_ ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis1 n vis1_m_ )
  **  (IntArray.full fin n fin_m_ )
  **  (IntArray.full vis2 n vis2_zero )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 )))) (tt)) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Z) (sid_l)) = n)) (PreH15 : (((@Zlength Z) (vis2_zero)) = n)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH19 : (csr1_faithful g radj_col_l radj_row_l )) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH24 : (0 <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH28 : (0 <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH31 : (AdjGraphValid g )) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH33 : ((csr_lo (0) (fadj_row_l)) = 0)),
  TT && emp 
|--
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_l_ fin_l_ vis1_zero fin_l0 timer_v_ n (u + 1 ) ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) ) ”
  &&  emp
).

Definition kosaraju_entail_wit_7_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 )))) (tt)) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Z) (sid_l)) = n)) (PreH15 : (((@Zlength Z) (vis2_zero)) = n)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH19 : (csr1_faithful g radj_col_l radj_row_l )) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH24 : (0 <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH28 : (0 <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH31 : (AdjGraphValid g )) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH33 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (phase1_sequence_refinement g radj_col_l radj_row_l vis1_l_ fin_l_ vis1_zero fin_l0 timer_v_ n (u + 1 ) )
.

Definition kosaraju_entail_wit_7_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (vis1_l_: (@list Z)) (fin_l_: (@list Z)) (timer_v_: Z)  (PreH1 : (csr_wf1 g radj_col_l radj_row_l vis1_l_ fin_l_ )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_l_ fin_l_ timer_v_ )) (PreH4 : (dfs1_sequence_extension g vis1_m fin_m timer vis1_l_ fin_l_ timer_v_ u )) (PreH5 : (dfs1_finish_prefix_marked fin_l_ vis1_l_ timer_v_ n )) (PreH6 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) ((@applyf unit (@ MonadErr.M  KSt unit)) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 )))) (tt)) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH7 : (0 <= timer_v_)) (PreH8 : (timer_v_ <= (count_nonzero (vis1_l_)))) (PreH9 : (timer <= timer_v_)) (PreH10 : (dfs1_timer_surplus_preserved vis1_m vis1_l_ timer timer_v_ )) (PreH11 : forall (w : Z), ((((0 <= w) /\ (w < n)) /\ (((@Znth Z) (w) (vis1_m) (0)) <> 0)) -> (((@Znth Z) (w) (vis1_l_) (0)) <> 0))) (PreH12 : (m = (m_of (fadj_row_l)))) (PreH13 : (m = (m_of (radj_row_l)))) (PreH14 : (((@Zlength Z) (sid_l)) = n)) (PreH15 : (((@Zlength Z) (vis2_zero)) = n)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH17 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH18 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH19 : (csr1_faithful g radj_col_l radj_row_l )) (PreH20 : ((adj_verts (g)) = n)) (PreH21 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH22 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH23 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH24 : (0 <= u)) (PreH25 : (u < n)) (PreH26 : (n <= 2147483646)) (PreH27 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH28 : (0 <= timer)) (PreH29 : (timer <= (count_nonzero (vis1_m)))) (PreH30 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH31 : (AdjGraphValid g )) (PreH32 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH33 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_l_) (fin_l_) (timer_v_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )
.

Definition kosaraju_entail_wit_8_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (vis1_m_: (@list Z)) (fin_m_: (@list Z)) (timer_: Z) (u: Z) (m: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_zero)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1 ) )) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_ )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis1 n vis1_m_ )
  **  (IntArray.full fin n fin_m_ )
  **  (IntArray.full vis2 n vis2_zero )
|--
  EX (vis1_m: (@list Z))  (fin_m: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z))  (pos_l_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= (u + 1 )) ”
  &&  “ ((u + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m fin_m vis1_zero fin_l0 timer_ n (u + 1 ) ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer_ n ) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_2 radj_row_l_2 n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n pos_l_2 )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_m_: (@list Z)) (fin_m_: (@list Z)) (timer_: Z) (u: Z) (m: Z)  (PreH1 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_zero)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1 ) )) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_ )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)),
  TT && emp 
|--
  “ (((@Zlength Z) (vis1_m_)) = n) ”
  &&  emp
).

Definition kosaraju_entail_wit_8_1_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (vis1_m_: (@list Z)) (fin_m_: (@list Z)) (timer_: Z) (u: Z) (m: Z)  (PreH1 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m_) (fin_m_) (timer_)) (dfs_finish_schedule (g) ((u + 1 )) (((n - u ) - 1 ))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH2 : ((adj_verts (g)) = n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis2_zero)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (0 <= u)) (PreH11 : (u < n)) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m_ fin_m_ vis1_zero fin_l0 timer_ n (u + 1 ) )) (PreH13 : (dfs1_finish_prefix_marked fin_m_ vis1_m_ timer_ n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m_ fin_m_ timer_ )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH19 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (((@Zlength Z) (vis1_m_)) = n)
.

Definition kosaraju_entail_wit_8_2 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : ((Znth u vis1_m 0) <> 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
|--
  EX (vis1_m_2: (@list Z))  (fin_m_2: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z))  (pos_l_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= (u + 1 )) ”
  &&  “ ((u + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m_2)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer n (u + 1 ) ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m_2 vis1_m_2 timer n ) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_2 radj_row_l_2 n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n pos_l_2 )
  **  (IntArray.full vis1 n vis1_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  (IntArray.full vis2 n vis2_zero )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) <> 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  TT && emp 
|--
  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n (u + 1 ) ) ”
  &&  emp
).

Definition kosaraju_entail_wit_8_2_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : ((Znth u vis1_m 0) <> 0)) (PreH2 : (u < n)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (0 <= u)) (PreH8 : (u <= n)) (PreH9 : (((@Zlength Z) (sid_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_zero)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH13 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH14 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH15 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH19 : (AdjGraphValid g )) (PreH20 : ((adj_verts (g)) = n)),
  (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n (u + 1 ) )
.

Definition kosaraju_entail_wit_9 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
|--
  EX (fin_m_2: (@list Z))  (order_l: (@list Z))  (vis1_m_2: (@list Z))  (vis2_m: (@list Z))  (sid_m: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (fin_m_2)) = n) ”
  &&  “ (((@Zlength Z) (order_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m_2)) = n) ”
  &&  “ (((@Zlength Z) (vis2_m)) = n) ”
  &&  “ (((@Zlength Z) (sid_m)) = n) ”
  &&  “ forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0)) ”
  &&  “ forall (u_2 : Z), (((0 <= u_2) /\ (u_2 < 0)) -> (((@Znth Z) (u_2) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u_2 )) (fin_m_2) (0)))) ”
  &&  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer n n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m_2 )
  **  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  TT && emp 
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_zero sid_l ) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n n ) ”
  &&  “ forall (u_2 : Z), (((0 <= u_2) /\ (u_2 < 0)) -> (((@Znth Z) (u_2) (pos_l) (0)) = ((@Znth Z) (((n - 1 ) - u_2 )) (fin_m) (0)))) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  “ (((@Zlength Z) (fin_m)) = n) ”
  &&  emp
).

Definition kosaraju_entail_wit_9_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  (csr_wf2 g fadj_col_l fadj_row_l vis2_zero sid_l )
.

Definition kosaraju_entail_wit_9_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n n )
.

Definition kosaraju_entail_wit_9_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  forall (u_2 : Z), (((0 <= u_2) /\ (u_2 < 0)) -> (((@Znth Z) (u_2) (pos_l) (0)) = ((@Znth Z) (((n - 1 ) - u_2 )) (fin_m) (0))))
.

Definition kosaraju_entail_wit_9_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  (((@Zlength Z) (pos_l)) = n)
.

Definition kosaraju_entail_wit_9_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (u: Z) (timer: Z)  (PreH1 : (u >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  (((@Zlength Z) (fin_m)) = n)
.

Definition kosaraju_entail_wit_10 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full pos n ((@replace_Znth Z) (i) ((Znth ((n - 1 ) - i ) fin_m 0)) (order_l)) )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  EX (fin_m_2: (@list Z))  (order_l_2: (@list Z))  (vis1_m_2: (@list Z))  (vis2_m_2: (@list Z))  (sid_m_2: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (fin_m_2)) = n) ”
  &&  “ (((@Zlength Z) (order_l_2)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m_2)) = n) ”
  &&  “ (((@Zlength Z) (vis2_m_2)) = n) ”
  &&  “ (((@Zlength Z) (sid_m_2)) = n) ”
  &&  “ forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m_2) (0)) = 0)) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < (i + 1 ))) -> (((@Znth Z) (u) (order_l_2) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m_2) (0)))) ”
  &&  “ (phase1_sequence_refinement g radj_col_l_2 radj_row_l_2 vis1_m_2 fin_m_2 vis1_zero fin_l0 timer_m n n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2 ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m_2 )
  **  (IntArray.full vis2 n vis2_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n order_l_2 )
  **  (IntArray.full vis1 n vis1_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  TT && emp 
|--
  “ forall (u : Z), (((0 <= u) /\ (u < (i + 1 ))) -> (((@Znth Z) (u) (((@replace_Znth Z) (i) ((Znth ((n - 1 ) - i ) fin_m 0)) (order_l))) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0)))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth ((n - 1 ) - i ) fin_m 0)) (order_l)))) = n) ”
  &&  emp
).

Definition kosaraju_entail_wit_10_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  forall (u : Z), (((0 <= u) /\ (u < (i + 1 ))) -> (((@Znth Z) (u) (((@replace_Znth Z) (i) ((Znth ((n - 1 ) - i ) fin_m 0)) (order_l))) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))
.

Definition kosaraju_entail_wit_10_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth ((n - 1 ) - i ) fin_m 0)) (order_l)))) = n)
.

Definition kosaraju_entail_wit_11 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  EX (fin_m_2: (@list Z))  (order_l_2: (@list Z))  (vis1_m_2: (@list Z))  (vis2_m_2: (@list Z))  (sid_m_2: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n 0 ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2 ) ”
  &&  “ ((0 = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0)))))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m_2 )
  **  (IntArray.full vis2 n vis2_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n order_l_2 )
  **  (IntArray.full vis1 n vis1_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  TT && emp 
|--
  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n 0 ) ”
  &&  emp
).

Definition kosaraju_entail_wit_11_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n 0 )
.

Definition kosaraju_entail_wit_12 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH13 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH15 : ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))),
  (IntArray.full pos n order_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (Znth k order_l 0)) ”
  &&  “ ((Znth k order_l 0) < n) ”
  &&  “ ((Znth k order_l 0) = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH13 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH15 : ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))),
  TT && emp 
|--
  “ ((Znth k order_l 0) < n) ”
  &&  “ (0 <= (Znth k order_l 0)) ”
  &&  emp
).

Definition kosaraju_entail_wit_12_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH13 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH15 : ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))),
  ((Znth k order_l 0) < n)
.

Definition kosaraju_entail_wit_12_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z)  (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH13 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH15 : ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))),
  (0 <= (Znth k order_l 0))
.

Definition kosaraju_entail_wit_13 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : ((Znth root vis2_m 0) = 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full sid n ((@replace_Znth Z) (root) (root) (sid_m)) )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  EX (sid_m1: (@list Z)) ,
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1 ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (((@Znth Z) (root) (vis2_m) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (sid_m1) (0)) = root) ”
  &&  “ (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full sid n sid_m1 )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z)  (PreH1 : ((Znth root vis2_m 0) = 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  TT && emp 
|--
  “ (((@Znth Z) (root) (((@replace_Znth Z) (root) (root) (sid_m))) (0)) = root) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m ((@replace_Znth Z) (root) (root) (sid_m)) ) ”
  &&  emp
).

Definition kosaraju_entail_wit_13_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z)  (PreH1 : ((Znth root vis2_m 0) = 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (((@Znth Z) (root) (((@replace_Znth Z) (root) (root) (sid_m))) (0)) = root)
.

Definition kosaraju_entail_wit_13_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z)  (PreH1 : ((Znth root vis2_m 0) = 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (csr_wf2 g fadj_col_l fadj_row_l vis2_m ((@replace_Znth Z) (root) (root) (sid_m)) )
.

Definition kosaraju_entail_wit_14 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (sid_m1: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (vis2_l_: (@list Z)) (sid_l_: (@list Z))  (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_l_ sid_l_ root root n )) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_l_ sid_l_ root )) (PreH3 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_l_ sid_l_ timer_m n (k + 1 ) )) (PreH4 : (csr_wf2 g fadj_col_l fadj_row_l vis2_l_ sid_l_ )) (PreH5 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH6 : (AdjGraphValid g )) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH9 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH10 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1 )) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (m = (m_of (fadj_row_l)))) (PreH17 : (m = (m_of (radj_row_l)))) (PreH18 : (1 <= n)) (PreH19 : (n <= 2147483646)) (PreH20 : (0 <= k)) (PreH21 : (k < n)) (PreH22 : (0 <= root)) (PreH23 : (root < n)) (PreH24 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH25 : (((@Znth Z) (root) (vis2_m) (0)) = 0)) (PreH26 : (((@Znth Z) (root) (sid_m1) (0)) = root)) (PreH27 : (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m)))) (PreH28 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_l_ )
  **  (IntArray.full sid n sid_l_ )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  EX (vis2_m_: (@list Z))  (sid_m_: (@list Z)) ,
  “ (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n ) ”
  &&  “ (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root ) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_ ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (((@Znth Z) (root) (vis2_m) (0)) = 0) ”
  &&  “ (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1 ) ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_m_ )
  **  (IntArray.full sid n sid_m_ )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
.

Definition kosaraju_entail_wit_15_1 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (sid_m1: (@list Z)) (vis2_m_: (@list Z)) (sid_m_: (@list Z)) (root: Z) (m: Z) (k: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n )) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root )) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_ )) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH8 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (0 <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH18 : (((@Znth Z) (root) (vis2_m) (0)) = 0)) (PreH19 : (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1 ) )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_m_ )
  **  (IntArray.full sid n sid_m_ )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  EX (fin_m_2: (@list Z))  (order_l_2: (@list Z))  (vis1_m_2: (@list Z))  (vis2_m_2: (@list Z))  (sid_m_2: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (k + 1 ) ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2 ) ”
  &&  “ (((k + 1 ) = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0)))))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m_2 )
  **  (IntArray.full vis2 n vis2_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n order_l_2 )
  **  (IntArray.full vis1 n vis1_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (sid_m1: (@list Z)) (vis2_m_: (@list Z)) (sid_m_: (@list Z)) (root: Z) (m: Z) (k: Z)  (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n )) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root )) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_ )) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH8 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (0 <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH18 : (((@Znth Z) (root) (vis2_m) (0)) = 0)) (PreH19 : (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1 ) )),
  TT && emp 
|--
  “ (((k + 1 ) = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m_) (0)) = ((@Znth Z) (v) (sid_m_) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m_) (0)) = ((@Znth Z) (v) (sid_m_) (0)))))))) ”
  &&  emp
).

Definition kosaraju_entail_wit_15_1_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (sid_m1: (@list Z)) (vis2_m_: (@list Z)) (sid_m_: (@list Z)) (root: Z) (m: Z) (k: Z)  (PreH1 : (dfs2_high_level_post g fadj_col_l fadj_row_l vis2_m sid_m1 vis2_m_ sid_m_ root root n )) (PreH2 : (dfs2_phase2_post g n vis2_m sid_m1 vis2_m_ sid_m_ root )) (PreH3 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m_ sid_m_ )) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : ((adj_verts (g)) = n)) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH8 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 2147483646)) (PreH13 : (0 <= k)) (PreH14 : (k < n)) (PreH15 : (0 <= root)) (PreH16 : (root < n)) (PreH17 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH18 : (((@Znth Z) (root) (vis2_m) (0)) = 0)) (PreH19 : (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m)))) (PreH20 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m_ sid_m_ timer_m n (k + 1 ) )),
  (((k + 1 ) = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m_) (0)) = ((@Znth Z) (v) (sid_m_) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m_) (0)) = ((@Znth Z) (v) (sid_m_) (0))))))))
.

Definition kosaraju_entail_wit_15_2 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : ((Znth root vis2_m 0) <> 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  EX (fin_m_2: (@list Z))  (order_l_2: (@list Z))  (vis1_m_2: (@list Z))  (vis2_m_2: (@list Z))  (sid_m_2: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z)) ,
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m_2 order_l_2 vis1_m_2 vis2_m_2 sid_m_2 timer_m n (k + 1 ) ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m_2 sid_m_2 ) ”
  &&  “ (((k + 1 ) = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0)))))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m_2 )
  **  (IntArray.full vis2 n vis2_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  (IntArray.full radj_col (m_of (radj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n order_l_2 )
  **  (IntArray.full vis1 n vis1_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z)  (PreH1 : ((Znth root vis2_m 0) <> 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  TT && emp 
|--
  “ (((k + 1 ) = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n (k + 1 ) ) ”
  &&  emp
).

Definition kosaraju_entail_wit_15_2_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z)  (PreH1 : ((Znth root vis2_m 0) <> 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (((k + 1 ) = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))
.

Definition kosaraju_entail_wit_15_2_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z)  (PreH1 : ((Znth root vis2_m 0) <> 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n (k + 1 ) )
.

Definition kosaraju_entail_wit_16 :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (k >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH13 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH15 : ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  EX (sid_m_2: (@list Z))  (vis2_m_2: (@list Z))  (fin_m_2: (@list Z))  (order_l_2: (@list Z))  (vis1_m_2: (@list Z))  (radj_col_l_2: (@list Z))  (radj_row_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l_2))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m_2) (0)) = ((@Znth Z) (v) (sid_m_2) (0))))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m_2 )
  **  (IntArray.full radj_col m radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n order_l_2 )
  **  (IntArray.full vis1 n vis1_m_2 )
  **  (IntArray.full fin n fin_m_2 )
  **  (IntArray.full vis2 n vis2_m_2 )
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (radj_col: Z)  (PreH1 : (k >= n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH13 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH15 : ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))),
  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
|--
  EX (radj_col_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))) ”
  &&  (IntArray.full radj_col m radj_col_l_2 )
).

Definition kosaraju_return_wit_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (sid_m: (@list Z)) (radj_row_l: (@list Z)) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
|--
  EX (sid_l_: (@list Z)) ,
  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_l_) (0)) = ((@Znth Z) (v) (sid_l_) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_l_) (0)) = ((@Znth Z) (v) (sid_l_) (0))))))) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l_ )
.

Definition kosaraju_partial_solve_wit_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : (AdjGraphValid g )) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH6 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (((fadj_row + (n * sizeof(INT)))) # Int  |-> (Znth n fadj_row_l 0))
  **  (IntArray.missing_i fadj_row n 0 (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
.

Definition kosaraju_partial_solve_wit_2_pure :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : (AdjGraphValid g )) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH6 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : ((m_of (fadj_row_l)) > 0)),
  ((( &( "radj_col" ) )) # Ptr  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth n fadj_row_l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ ((Znth n fadj_row_l 0) > 0) ”
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : ((Znth n fadj_row_l 0) <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : ((Znth n fadj_row_l 0) >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH8 : (AdjGraphValid g )) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : ((m_of (fadj_row_l)) > 0)),
  ((( &( "radj_col" ) )) # Ptr  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth n fadj_row_l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ ((Znth n fadj_row_l 0) > 0) ”
).

Definition kosaraju_partial_solve_wit_2_pure_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : ((Znth n fadj_row_l 0) <= INT_MAX)) (PreH3 : (n >= INT_MIN)) (PreH4 : ((Znth n fadj_row_l 0) >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH8 : (AdjGraphValid g )) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : ((m_of (fadj_row_l)) > 0)),
  ((( &( "radj_col" ) )) # Ptr  |->_)
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  ((( &( "m" ) )) # Int  |-> (Znth n fadj_row_l 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ ((Znth n fadj_row_l 0) > 0) ”
.

Definition kosaraju_partial_solve_wit_2_aux :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH4 : (AdjGraphValid g )) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH6 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH7 : ((adj_verts (g)) = n)) (PreH8 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ ((Znth n fadj_row_l 0) > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
.

Definition kosaraju_partial_solve_wit_2 := kosaraju_partial_solve_wit_2_pure -> kosaraju_partial_solve_wit_2_aux.

Definition kosaraju_partial_solve_wit_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH5 : (AdjGraphValid g )) (PreH6 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH7 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH8 : ((adj_verts (g)) = n)) (PreH9 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ ((n + 1 ) > 0) ”
  &&  “ (((@Zlength Z) (l)) = (Znth n fadj_row_l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
.

Definition kosaraju_partial_solve_wit_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z)) (retval_2: Z) (l_2: (@list Z))  (PreH1 : (((@Zlength Z) (l_2)) = (n + 1 ))) (PreH2 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH6 : (AdjGraphValid g )) (PreH7 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH8 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH9 : ((adj_verts (g)) = n)) (PreH10 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = (Znth n fadj_row_l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
.

Definition kosaraju_partial_solve_wit_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z)) (retval_2: Z) (l_2: (@list Z)) (retval_3: Z) (l_3: (@list Z))  (PreH1 : (((@Zlength Z) (l_3)) = n)) (PreH2 : (((@Zlength Z) (l_2)) = (n + 1 ))) (PreH3 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH7 : (AdjGraphValid g )) (PreH8 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH9 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH10 : ((adj_verts (g)) = n)) (PreH11 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full retval_3 n l_3 )
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_3)) = n) ”
  &&  “ (((@Zlength Z) (l_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = (Znth n fadj_row_l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (IntArray.full retval_3 n l_3 )
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
.

Definition kosaraju_partial_solve_wit_6 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z)) (retval_2: Z) (l_2: (@list Z)) (retval_3: Z) (l_3: (@list Z)) (retval_4: Z) (l_4: (@list Z))  (PreH1 : (((@Zlength Z) (l_4)) = n)) (PreH2 : (((@Zlength Z) (l_3)) = n)) (PreH3 : (((@Zlength Z) (l_2)) = (n + 1 ))) (PreH4 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH5 : (1 <= n)) (PreH6 : (n <= 2147483646)) (PreH7 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH8 : (AdjGraphValid g )) (PreH9 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH10 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full retval_4 n l_4 )
  **  (IntArray.full retval_3 n l_3 )
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_4)) = n) ”
  &&  “ (((@Zlength Z) (l_3)) = n) ”
  &&  “ (((@Zlength Z) (l_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = (Znth n fadj_row_l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (IntArray.full retval_4 n l_4 )
  **  (IntArray.full retval_3 n l_3 )
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
.

Definition kosaraju_partial_solve_wit_7 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (retval: Z) (l: (@list Z)) (retval_2: Z) (l_2: (@list Z)) (retval_3: Z) (l_3: (@list Z)) (retval_4: Z) (l_4: (@list Z)) (retval_5: Z) (l_5: (@list Z))  (PreH1 : (((@Zlength Z) (l_5)) = n)) (PreH2 : (((@Zlength Z) (l_4)) = n)) (PreH3 : (((@Zlength Z) (l_3)) = n)) (PreH4 : (((@Zlength Z) (l_2)) = (n + 1 ))) (PreH5 : (((@Zlength Z) (l)) = (Znth n fadj_row_l 0))) (PreH6 : (1 <= n)) (PreH7 : (n <= 2147483646)) (PreH8 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH9 : (AdjGraphValid g )) (PreH10 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH11 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH12 : ((adj_verts (g)) = n)) (PreH13 : ((m_of (fadj_row_l)) > 0)),
  (IntArray.full retval_5 n l_5 )
  **  (IntArray.full retval_4 n l_4 )
  **  (IntArray.full retval_3 n l_3 )
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
|--
  “ (n > 0) ”
  &&  “ (((@Zlength Z) (l_5)) = n) ”
  &&  “ (((@Zlength Z) (l_4)) = n) ”
  &&  “ (((@Zlength Z) (l_3)) = n) ”
  &&  “ (((@Zlength Z) (l_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (l)) = (Znth n fadj_row_l 0)) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ ((m_of (fadj_row_l)) > 0) ”
  &&  (IntArray.full retval_5 n l_5 )
  **  (IntArray.full retval_4 n l_4 )
  **  (IntArray.full retval_3 n l_3 )
  **  (IntArray.full retval_2 (n + 1 ) l_2 )
  **  (IntArray.full retval (Znth n fadj_row_l 0) l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full sid n sid_l )
.

Definition kosaraju_partial_solve_wit_8 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full vis1 n vm )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vm2 )
|--
  “ (u < n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (timer = 0) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (fin_l0)) = n) ”
  &&  “ (((@Zlength Z) (vm)) = n) ”
  &&  “ (((@Zlength Z) (vm2)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0)) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (((vis1 + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i vis1 u 0 n vm )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vm2 )
.

Definition kosaraju_partial_solve_wit_9 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vm: (@list Z)) (vm2: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= u)) (PreH6 : (u <= n)) (PreH7 : (timer = 0)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (fin_l0)) = n)) (PreH10 : (((@Zlength Z) (vm)) = n)) (PreH11 : (((@Zlength Z) (vm2)) = n)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0))) (PreH14 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH15 : (AdjGraphValid g )) (PreH16 : ((adj_verts (g)) = n)) (PreH17 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH18 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full vis1 n ((@replace_Znth Z) (u) (0) (vm)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vm2 )
|--
  “ (u < n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (timer = 0) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (fin_l0)) = n) ”
  &&  “ (((@Zlength Z) (vm)) = n) ”
  &&  “ (((@Zlength Z) (vm2)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < u)) -> (((@Znth Z) (i) (vm2) (0)) = 0)) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (((vis2 + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i vis2 u 0 n vm2 )
  **  (IntArray.full vis1 n ((@replace_Znth Z) (u) (0) (vm)) )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col m radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full fin n fin_l0 )
.

Definition kosaraju_partial_solve_wit_10_pure :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (timer = 0)) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis1_zero)) = n)) (PreH7 : (((@Zlength Z) (vis2_zero)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : (AdjGraphValid g )) (PreH12 : ((adj_verts (g)) = n)) (PreH13 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH14 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (((@Zlength Z) (pos_l0)) = n) ”
  &&  “ (((@Zlength Z) (radj_row_l0)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (radj_col_l0)) = m) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (0 <= m) ”
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = 0)) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis1_zero)) = n)) (PreH13 : (((@Zlength Z) (vis2_zero)) = n)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (0 <= m) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (((@Zlength Z) (radj_col_l0)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l0)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l0)) = n) ”
).

Definition kosaraju_partial_solve_wit_10_pure_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = 0)) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis1_zero)) = n)) (PreH13 : (((@Zlength Z) (vis2_zero)) = n)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (0 <= m) ”
.

Definition kosaraju_partial_solve_wit_10_pure_split_goal_2 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = 0)) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis1_zero)) = n)) (PreH13 : (((@Zlength Z) (vis2_zero)) = n)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (m <= 2147483646) ”
.

Definition kosaraju_partial_solve_wit_10_pure_split_goal_3 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = 0)) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis1_zero)) = n)) (PreH13 : (((@Zlength Z) (vis2_zero)) = n)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (((@Zlength Z) (radj_col_l0)) = m) ”
.

Definition kosaraju_partial_solve_wit_10_pure_split_goal_4 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = 0)) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis1_zero)) = n)) (PreH13 : (((@Zlength Z) (vis2_zero)) = n)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (((@Zlength Z) (radj_row_l0)) = (n + 1 )) ”
.

Definition kosaraju_partial_solve_wit_10_pure_split_goal_5 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (timer <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (timer >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (1 <= n)) (PreH9 : (n <= 2147483646)) (PreH10 : (timer = 0)) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis1_zero)) = n)) (PreH13 : (((@Zlength Z) (vis2_zero)) = n)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l0 )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_zero )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_l0 )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (((@Zlength Z) (pos_l0)) = n) ”
.

Definition kosaraju_partial_solve_wit_10_aux :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (radj_col_l0: (@list Z)) (radj_row_l0: (@list Z)) (pos_l0: (@list Z)) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (m: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2147483646)) (PreH4 : (timer = 0)) (PreH5 : (((@Zlength Z) (sid_l)) = n)) (PreH6 : (((@Zlength Z) (vis1_zero)) = n)) (PreH7 : (((@Zlength Z) (vis2_zero)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH10 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH11 : (AdjGraphValid g )) (PreH12 : ((adj_verts (g)) = n)) (PreH13 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH14 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full vis1 n vis1_zero )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l0)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l0)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l0)) = n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (timer = 0) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_zero)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis1_zero) (0)) = 0)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l0 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l0 )
  **  (IntArray.full pos n pos_l0 )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full vis1 n vis1_zero )
  **  (IntArray.full fin n fin_l0 )
  **  (IntArray.full vis2 n vis2_zero )
.

Definition kosaraju_partial_solve_wit_10 := kosaraju_partial_solve_wit_10_pure -> kosaraju_partial_solve_wit_10_aux.

Definition kosaraju_partial_solve_wit_11 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (u: Z) (timer: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= u)) (PreH7 : (u <= n)) (PreH8 : (((@Zlength Z) (sid_l)) = n)) (PreH9 : (((@Zlength Z) (vis1_m)) = n)) (PreH10 : (((@Zlength Z) (vis2_zero)) = n)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH12 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH13 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH16 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH17 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH18 : (AdjGraphValid g )) (PreH19 : ((adj_verts (g)) = n)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (u < n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= n) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n ) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  (((vis1 + (u * sizeof(INT)))) # Int  |-> (Znth u vis1_m 0))
  **  (IntArray.missing_i vis1 u 0 n vis1_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
.

Definition kosaraju_partial_solve_wit_12_pure :=
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (((@Zlength Z) (sid_l)) = n)) (PreH4 : (((@Zlength Z) (vis2_zero)) = n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH6 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH7 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH8 : (csr1_faithful g radj_col_l radj_row_l )) (PreH9 : ((adj_verts (g)) = n)) (PreH10 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH11 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH12 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH13 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH14 : (0 <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH18 : (0 <= timer)) (PreH19 : (timer <= (count_nonzero (vis1_m)))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH21 : (AdjGraphValid g )) (PreH22 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH23 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (timer < n) ”
) \/
(
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (timer <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (u >= INT_MIN)) (PreH6 : (timer >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis2_zero)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH16 : (csr1_faithful g radj_col_l radj_row_l )) (PreH17 : ((adj_verts (g)) = n)) (PreH18 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH19 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH21 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH22 : (0 <= u)) (PreH23 : (u < n)) (PreH24 : (n <= 2147483646)) (PreH25 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH26 : (0 <= timer)) (PreH27 : (timer <= (count_nonzero (vis1_m)))) (PreH28 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH29 : (AdjGraphValid g )) (PreH30 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH31 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (timer < n) ”
).

Definition kosaraju_partial_solve_wit_12_pure_split_goal_1 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (u <= INT_MAX)) (PreH2 : (timer <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (u >= INT_MIN)) (PreH6 : (timer >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (m = (m_of (fadj_row_l)))) (PreH10 : (m = (m_of (radj_row_l)))) (PreH11 : (((@Zlength Z) (sid_l)) = n)) (PreH12 : (((@Zlength Z) (vis2_zero)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH14 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH15 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH16 : (csr1_faithful g radj_col_l radj_row_l )) (PreH17 : ((adj_verts (g)) = n)) (PreH18 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH19 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH20 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH21 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH22 : (0 <= u)) (PreH23 : (u < n)) (PreH24 : (n <= 2147483646)) (PreH25 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH26 : (0 <= timer)) (PreH27 : (timer <= (count_nonzero (vis1_m)))) (PreH28 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH29 : (AdjGraphValid g )) (PreH30 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH31 : ((csr_lo (0) (fadj_row_l)) = 0)),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "fadj_col" ) )) # Ptr  |-> fadj_col)
  **  ((( &( "fadj_row" ) )) # Ptr  |-> fadj_row)
  **  ((( &( "sid" ) )) # Ptr  |-> sid)
  **  ((( &( "timer" ) )) # Int  |-> timer)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  ((( &( "radj_col" ) )) # Ptr  |-> radj_col)
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  ((( &( "radj_row" ) )) # Ptr  |-> radj_row)
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  ((( &( "pos" ) )) # Ptr  |-> pos)
  **  (IntArray.full pos n pos_l )
  **  ((( &( "vis1" ) )) # Ptr  |-> vis1)
  **  (IntArray.full vis1 n vis1_m )
  **  ((( &( "fin" ) )) # Ptr  |-> fin)
  **  (IntArray.full fin n fin_m )
  **  ((( &( "vis2" ) )) # Ptr  |-> vis2)
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (timer < n) ”
.

Definition kosaraju_partial_solve_wit_12_aux :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (sid_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (vis2_zero: (@list Z)) (vis1_m: (@list Z)) (fin_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (m: Z) (timer: Z) (u: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (((@Zlength Z) (sid_l)) = n)) (PreH4 : (((@Zlength Z) (vis2_zero)) = n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0))) (PreH6 : (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n )) (PreH7 : (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m )) (PreH8 : (csr1_faithful g radj_col_l radj_row_l )) (PreH9 : ((adj_verts (g)) = n)) (PreH10 : (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer )) (PreH11 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u )) (PreH12 : (dfs1_finish_prefix_marked fin_m vis1_m timer n )) (PreH13 : ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) )) (PreH14 : (0 <= u)) (PreH15 : (u < n)) (PreH16 : (n <= 2147483646)) (PreH17 : (((@Znth Z) (u) (vis1_m) (0)) = 0)) (PreH18 : (0 <= timer)) (PreH19 : (timer <= (count_nonzero (vis1_m)))) (PreH20 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH21 : (AdjGraphValid g )) (PreH22 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH23 : ((csr_lo (0) (fadj_row_l)) = 0)),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_zero )
|--
  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) = 0) ”
  &&  “ (0 <= timer) ”
  &&  “ (timer <= (count_nonzero (vis1_m))) ”
  &&  “ (timer < n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (((@Zlength Z) (sid_l)) = n) ”
  &&  “ (((@Zlength Z) (vis2_zero)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((@Znth Z) (i) (vis2_zero) (0)) = 0)) ”
  &&  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l radj_row_l n ) ”
  &&  “ (csr_wf1 g radj_col_l radj_row_l vis1_m fin_m ) ”
  &&  “ (csr1_faithful g radj_col_l radj_row_l ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (dfs1_sequence_state_ready g radj_col_l radj_row_l vis1_m fin_m timer ) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer n u ) ”
  &&  “ (dfs1_finish_prefix_marked fin_m vis1_m timer n ) ”
  &&  “ ((@safeExec KSt unit) (pre_dfs1_sequence (g) (radj_col_l) (radj_row_l) (vis1_m) (fin_m) (timer)) ((@Monad.bind ( MonadErr.M  KSt) _ unit unit) ((dfs_finish (g) (u))) ((dfs_finish_scheduleK (g) ((u + 1 )) (((n - u ) - 1 ))))) ((@result_state KSt unit) ((pre_dfs1_sequence_initial (g) (radj_col_l) (radj_row_l) (vis1_zero) (fin_l0) (n))) ((dfs_finish_schedule (g) (0) (n)))) ) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (((@Znth Z) (u) (vis1_m) (0)) = 0) ”
  &&  “ (0 <= timer) ”
  &&  “ (timer <= (count_nonzero (vis1_m))) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_l )
  **  (IntArray.full pos n pos_l )
  **  (IntArray.full vis2 n vis2_zero )
.

Definition kosaraju_partial_solve_wit_12 := kosaraju_partial_solve_wit_12_pure -> kosaraju_partial_solve_wit_12_aux.

Definition kosaraju_partial_solve_wit_13 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (i < n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (fin_m)) = n) ”
  &&  “ (((@Zlength Z) (order_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m)) = n) ”
  &&  “ (((@Zlength Z) (vis2_m)) = n) ”
  &&  “ (((@Zlength Z) (sid_m)) = n) ”
  &&  “ forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0)) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0)))) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  (((fin + (((n - 1 ) - i ) * sizeof(INT)))) # Int  |-> (Znth ((n - 1 ) - i ) fin_m 0))
  **  (IntArray.missing_i fin ((n - 1 ) - i ) 0 n fin_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
.

Definition kosaraju_partial_solve_wit_14 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_l0: (@list Z)) (vis1_zero: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (i: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (i < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (fin_m)) = n)) (PreH9 : (((@Zlength Z) (order_l)) = n)) (PreH10 : (((@Zlength Z) (vis1_m)) = n)) (PreH11 : (((@Zlength Z) (vis2_m)) = n)) (PreH12 : (((@Zlength Z) (sid_m)) = n)) (PreH13 : forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0))) (PreH14 : forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0))))) (PreH15 : (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n )) (PreH16 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH17 : (AdjGraphValid g )) (PreH18 : ((adj_verts (g)) = n)) (PreH19 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH20 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH21 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full fin n fin_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (i < n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (fin_m)) = n) ”
  &&  “ (((@Zlength Z) (order_l)) = n) ”
  &&  “ (((@Zlength Z) (vis1_m)) = n) ”
  &&  “ (((@Zlength Z) (vis2_m)) = n) ”
  &&  “ (((@Zlength Z) (sid_m)) = n) ”
  &&  “ forall (u0 : Z), (((0 <= u0) /\ (u0 < n)) -> (((@Znth Z) (u0) (vis2_m) (0)) = 0)) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < i)) -> (((@Znth Z) (u) (order_l) (0)) = ((@Znth Z) (((n - 1 ) - u )) (fin_m) (0)))) ”
  &&  “ (phase1_sequence_refinement g radj_col_l radj_row_l vis1_m fin_m vis1_zero fin_l0 timer_m n n ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  (((pos + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i pos i 0 n order_l )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
.

Definition kosaraju_partial_solve_wit_15 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (k < n)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH9 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH10 : (AdjGraphValid g )) (PreH11 : ((adj_verts (g)) = n)) (PreH12 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH13 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH14 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )) (PreH15 : ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (k < n) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  “ ((k = n) -> forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))) ”
  &&  (((pos + (k * sizeof(INT)))) # Int  |-> (Znth k order_l 0))
  **  (IntArray.missing_i pos k 0 n order_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full vis1 n vis1_m )
.

Definition kosaraju_partial_solve_wit_16 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (m = (m_of (fadj_row_l)))) (PreH2 : (m = (m_of (radj_row_l)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2147483646)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= root)) (PreH8 : (root < n)) (PreH9 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH10 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH11 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH12 : (AdjGraphValid g )) (PreH13 : ((adj_verts (g)) = n)) (PreH14 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH15 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH16 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  (((vis2 + (root * sizeof(INT)))) # Int  |-> (Znth root vis2_m 0))
  **  (IntArray.missing_i vis2 root 0 n vis2_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
.

Definition kosaraju_partial_solve_wit_17 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : ((Znth root vis2_m 0) = 0)) (PreH2 : (m = (m_of (fadj_row_l)))) (PreH3 : (m = (m_of (radj_row_l)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2147483646)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= root)) (PreH9 : (root < n)) (PreH10 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH11 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )) (PreH12 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH13 : (AdjGraphValid g )) (PreH14 : ((adj_verts (g)) = n)) (PreH15 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH16 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH17 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m )),
  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  “ ((Znth root vis2_m 0) = 0) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m ) ”
  &&  (((sid + (root * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i sid root 0 n sid_m )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
.

Definition kosaraju_partial_solve_wit_18 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (vis2_m: (@list Z)) (sid_m: (@list Z)) (timer_m: Z) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (sid_m1: (@list Z)) (m: Z) (k: Z) (root: Z) (vis2: Z) (fin: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z)  (PreH1 : (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1 )) (PreH2 : (csr2_faithful g fadj_col_l fadj_row_l )) (PreH3 : (AdjGraphValid g )) (PreH4 : ((adj_verts (g)) = n)) (PreH5 : (csr_wf2_core g fadj_col_l fadj_row_l )) (PreH6 : ((csr_lo (0) (fadj_row_l)) = 0)) (PreH7 : (m = (m_of (fadj_row_l)))) (PreH8 : (m = (m_of (radj_row_l)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 2147483646)) (PreH11 : (0 <= k)) (PreH12 : (k < n)) (PreH13 : (0 <= root)) (PreH14 : (root < n)) (PreH15 : (root = ((@Znth Z) (k) (order_l) (0)))) (PreH16 : (((@Znth Z) (root) (vis2_m) (0)) = 0)) (PreH17 : (((@Znth Z) (root) (sid_m1) (0)) = root)) (PreH18 : (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m)))) (PreH19 : (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k )),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full sid n sid_m1 )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
|--
  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1 ) ”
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
  &&  “ (root = root) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (((@Znth Z) (root) (vis2_m) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (vis2_m) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (sid_m1) (0)) = root) ”
  &&  “ (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k ) ”
  &&  “ (csr_wf2 g fadj_col_l fadj_row_l vis2_m sid_m1 ) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= root) ”
  &&  “ (root < n) ”
  &&  “ (root = ((@Znth Z) (k) (order_l) (0))) ”
  &&  “ (((@Znth Z) (root) (vis2_m) (0)) = 0) ”
  &&  “ (((@Znth Z) (root) (sid_m1) (0)) = root) ”
  &&  “ (sid_m1 = ((@replace_Znth Z) (root) (root) (sid_m))) ”
  &&  “ (phase2_sequence_residual_refinement g fin_m order_l vis1_m vis2_m sid_m timer_m n k ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full sid n sid_m1 )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full radj_col (m_of (radj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
.

Definition kosaraju_partial_solve_wit_19 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (sid_m: (@list Z)) (vis2_m: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (radj_col: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full radj_col m radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))) ”
  &&  (IntArray.full radj_col m radj_col_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
.

Definition kosaraju_partial_solve_wit_20 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (sid_m: (@list Z)) (vis2_m: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (radj_row: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))) ”
  &&  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
.

Definition kosaraju_partial_solve_wit_21 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (sid_m: (@list Z)) (vis2_m: (@list Z)) (fin_m: (@list Z)) (order_l: (@list Z)) (vis1_m: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (pos: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full pos n order_l )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))) ”
  &&  (IntArray.full pos n order_l )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
.

Definition kosaraju_partial_solve_wit_22 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (sid_m: (@list Z)) (vis2_m: (@list Z)) (fin_m: (@list Z)) (vis1_m: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (vis1: Z) (fin: Z) (vis2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))) ”
  &&  (IntArray.full vis1 n vis1_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
.

Definition kosaraju_partial_solve_wit_23 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (sid_m: (@list Z)) (vis2_m: (@list Z)) (fin_m: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (fin: Z) (vis2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full fin n fin_m )
  **  (IntArray.full vis2 n vis2_m )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))) ”
  &&  (IntArray.full fin n fin_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
.

Definition kosaraju_partial_solve_wit_24 :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (n: Z) (fadj_col: Z) (fadj_row: Z) (sid: Z) (sid_m: (@list Z)) (vis2_m: (@list Z)) (radj_row_l: (@list Z)) (m: Z) (vis2: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 2147483646)) (PreH3 : (m = (m_of (fadj_row_l)))) (PreH4 : (m = (m_of (radj_row_l)))) (PreH5 : forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0)))))))),
  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
  **  (IntArray.full vis2 n vis2_m )
|--
  “ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m = (m_of (radj_row_l))) ”
  &&  “ forall (u : Z), (((0 <= u) /\ (u < n)) -> forall (v : Z), (((0 <= v) /\ (v < n)) -> (((((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))) -> (mutually_reachable g u v )) /\ ((mutually_reachable g u v ) -> (((@Znth Z) (u) (sid_m) (0)) = ((@Znth Z) (v) (sid_m) (0))))))) ”
  &&  (IntArray.full vis2 n vis2_m )
  **  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full sid n sid_m )
.

(* Shallow FunAssertion specs for transpose. *)
Definition transpose_sig : FuncSig := ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype.

Definition transpose_low_level_spec : naive_C_Rules.Spec transpose_sig :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (pos_l: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )))
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) (_ : unit) =>
  (EX (radj_col_l_: (@list Z))  (radj_row_l_: (@list Z))  (pos_l_: (@list Z)) ,
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )))
  F.

Definition transpose_high_level_spec : naive_C_Rules.Spec transpose_sig :=
  fun F =>
ALL (g: AdjGraph),
ALL (fadj_col_l: (@list Z)),
ALL (fadj_row_l: (@list Z)),
ALL (radj_col_l: (@list Z)),
ALL (radj_row_l: (@list Z)),
ALL (pos_l: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l )))
  (fun '((_ as n), ((_ as m), ((_ as fadj_col), ((_ as fadj_row), ((_ as radj_col), ((_ as radj_row), (_ as pos))))))) (_ : unit) =>
  (EX (radj_col_l_: (@list Z))  (radj_row_l_: (@list Z))  (pos_l_: (@list Z)) ,
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )))
  F.

Definition transpose_low_level_spec_entail_high_level_spec :=
forall (g: AdjGraph) (fadj_col_l: (@list Z)) (fadj_row_l: (@list Z)) (radj_col_l: (@list Z)) (radj_row_l: (@list Z)) (pos_l: (@list Z)) (n: Z) (m: Z) (fadj_col: Z) (fadj_row: Z) (radj_col: Z) (radj_row: Z) (pos: Z) ,
  (“ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g fadj_col_l fadj_row_l ) ”
  &&  “ ((csr_lo (0) (fadj_row_l)) = 0) ”
  &&  “ (csr2_faithful g fadj_col_l fadj_row_l ) ”
  &&  “ (AdjGraphValid g ) ”
  &&  “ ((adj_verts (g)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l )
  **  (IntArray.full pos n pos_l ))
|--
EX (g_2: AdjGraph) (fadj_col_l_2: (@list Z)) (fadj_row_l_2: (@list Z)) (radj_col_l_2: (@list Z)) (radj_row_l_2: (@list Z)) (pos_l_2: (@list Z)) ,
  (“ (1 <= n) ”
  &&  “ (n <= 2147483646) ”
  &&  “ (0 <= m) ”
  &&  “ (m = (m_of (fadj_row_l_2))) ”
  &&  “ (m <= 2147483646) ”
  &&  “ (csr_wf2_core g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ ((csr_lo (0) (fadj_row_l_2)) = 0) ”
  &&  “ (csr2_faithful g_2 fadj_col_l_2 fadj_row_l_2 ) ”
  &&  “ (AdjGraphValid g_2 ) ”
  &&  “ ((adj_verts (g_2)) = n) ”
  &&  “ (((@Zlength Z) (radj_col_l_2)) = m) ”
  &&  “ (((@Zlength Z) (radj_row_l_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pos_l_2)) = n) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full radj_col (m_of (fadj_row_l_2)) radj_col_l_2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_2 )
  **  (IntArray.full pos n pos_l_2 ))
  **
  (  (EX (radj_col_l__2: (@list Z))  (radj_row_l__2: (@list Z))  (pos_l__2: (@list Z)) ,
  “ (transpose_spec g_2 fadj_col_l_2 fadj_row_l_2 radj_col_l__2 radj_row_l__2 n ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l_2)) fadj_col_l_2 )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l_2 )
  **  (IntArray.full radj_col (m_of (fadj_row_l_2)) radj_col_l__2 )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l__2 )
  **  (IntArray.full pos n pos_l__2 ))
  -*
  (EX (radj_col_l_: (@list Z))  (radj_row_l_: (@list Z))  (pos_l_: (@list Z)) ,
  “ (transpose_spec g fadj_col_l fadj_row_l radj_col_l_ radj_row_l_ n ) ”
  &&  (IntArray.full fadj_col (m_of (fadj_row_l)) fadj_col_l )
  **  (IntArray.full fadj_row (n + 1 ) fadj_row_l )
  **  (IntArray.full radj_col (m_of (fadj_row_l)) radj_col_l_ )
  **  (IntArray.full radj_row (n + 1 ) radj_row_l_ )
  **  (IntArray.full pos n pos_l_ )))
.

(* Shallow FunAssertion specs for dfs2. *)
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

(* Shallow FunAssertion specs for dfs1. *)
Definition dfs1_sig : FuncSig := ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype.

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

Axiom proof_of_transpose_safety_wit_1 : transpose_safety_wit_1.
Axiom proof_of_transpose_safety_wit_2 : transpose_safety_wit_2.
Axiom proof_of_transpose_safety_wit_3 : transpose_safety_wit_3.
Axiom proof_of_transpose_safety_wit_4 : transpose_safety_wit_4.
Axiom proof_of_transpose_safety_wit_5 : transpose_safety_wit_5.
Axiom proof_of_transpose_safety_wit_6 : transpose_safety_wit_6.
Axiom proof_of_transpose_safety_wit_7 : transpose_safety_wit_7.
Axiom proof_of_transpose_safety_wit_8 : transpose_safety_wit_8.
Axiom proof_of_transpose_safety_wit_9 : transpose_safety_wit_9.
Axiom proof_of_transpose_safety_wit_10 : transpose_safety_wit_10.
Axiom proof_of_transpose_safety_wit_11 : transpose_safety_wit_11.
Axiom proof_of_transpose_safety_wit_12 : transpose_safety_wit_12.
Axiom proof_of_transpose_safety_wit_13 : transpose_safety_wit_13.
Axiom proof_of_transpose_safety_wit_14 : transpose_safety_wit_14.
Axiom proof_of_transpose_safety_wit_15 : transpose_safety_wit_15.
Axiom proof_of_transpose_safety_wit_16 : transpose_safety_wit_16.
Axiom proof_of_transpose_safety_wit_17 : transpose_safety_wit_17.
Axiom proof_of_transpose_safety_wit_18 : transpose_safety_wit_18.
Axiom proof_of_transpose_safety_wit_19 : transpose_safety_wit_19.
Axiom proof_of_transpose_safety_wit_20 : transpose_safety_wit_20.
Axiom proof_of_transpose_safety_wit_21 : transpose_safety_wit_21.
Axiom proof_of_transpose_safety_wit_22 : transpose_safety_wit_22.
Axiom proof_of_transpose_safety_wit_23 : transpose_safety_wit_23.
Axiom proof_of_transpose_entail_wit_1 : transpose_entail_wit_1.
Axiom proof_of_transpose_entail_wit_2 : transpose_entail_wit_2.
Axiom proof_of_transpose_entail_wit_3 : transpose_entail_wit_3.
Axiom proof_of_transpose_entail_wit_4 : transpose_entail_wit_4.
Axiom proof_of_transpose_entail_wit_5 : transpose_entail_wit_5.
Axiom proof_of_transpose_entail_wit_6 : transpose_entail_wit_6.
Axiom proof_of_transpose_entail_wit_7 : transpose_entail_wit_7.
Axiom proof_of_transpose_entail_wit_8 : transpose_entail_wit_8.
Axiom proof_of_transpose_entail_wit_9 : transpose_entail_wit_9.
Axiom proof_of_transpose_entail_wit_10 : transpose_entail_wit_10.
Axiom proof_of_transpose_entail_wit_11 : transpose_entail_wit_11.
Axiom proof_of_transpose_entail_wit_12 : transpose_entail_wit_12.
Axiom proof_of_transpose_entail_wit_13 : transpose_entail_wit_13.
Axiom proof_of_transpose_return_wit_1 : transpose_return_wit_1.
Axiom proof_of_transpose_partial_solve_wit_1 : transpose_partial_solve_wit_1.
Axiom proof_of_transpose_partial_solve_wit_2 : transpose_partial_solve_wit_2.
Axiom proof_of_transpose_partial_solve_wit_3 : transpose_partial_solve_wit_3.
Axiom proof_of_transpose_partial_solve_wit_4 : transpose_partial_solve_wit_4.
Axiom proof_of_transpose_partial_solve_wit_5 : transpose_partial_solve_wit_5.
Axiom proof_of_transpose_partial_solve_wit_6 : transpose_partial_solve_wit_6.
Axiom proof_of_transpose_partial_solve_wit_7 : transpose_partial_solve_wit_7.
Axiom proof_of_transpose_partial_solve_wit_8 : transpose_partial_solve_wit_8.
Axiom proof_of_transpose_partial_solve_wit_9 : transpose_partial_solve_wit_9.
Axiom proof_of_transpose_partial_solve_wit_10 : transpose_partial_solve_wit_10.
Axiom proof_of_transpose_partial_solve_wit_11 : transpose_partial_solve_wit_11.
Axiom proof_of_transpose_partial_solve_wit_12 : transpose_partial_solve_wit_12.
Axiom proof_of_transpose_partial_solve_wit_13 : transpose_partial_solve_wit_13.
Axiom proof_of_transpose_partial_solve_wit_14 : transpose_partial_solve_wit_14.
Axiom proof_of_kosaraju_safety_wit_1 : kosaraju_safety_wit_1.
Axiom proof_of_kosaraju_safety_wit_2 : kosaraju_safety_wit_2.
Axiom proof_of_kosaraju_safety_wit_3 : kosaraju_safety_wit_3.
Axiom proof_of_kosaraju_safety_wit_4 : kosaraju_safety_wit_4.
Axiom proof_of_kosaraju_safety_wit_5 : kosaraju_safety_wit_5.
Axiom proof_of_kosaraju_safety_wit_6 : kosaraju_safety_wit_6.
Axiom proof_of_kosaraju_safety_wit_7 : kosaraju_safety_wit_7.
Axiom proof_of_kosaraju_safety_wit_8 : kosaraju_safety_wit_8.
Axiom proof_of_kosaraju_safety_wit_9 : kosaraju_safety_wit_9.
Axiom proof_of_kosaraju_safety_wit_10 : kosaraju_safety_wit_10.
Axiom proof_of_kosaraju_safety_wit_11 : kosaraju_safety_wit_11.
Axiom proof_of_kosaraju_safety_wit_12 : kosaraju_safety_wit_12.
Axiom proof_of_kosaraju_safety_wit_13 : kosaraju_safety_wit_13.
Axiom proof_of_kosaraju_safety_wit_14 : kosaraju_safety_wit_14.
Axiom proof_of_kosaraju_safety_wit_15 : kosaraju_safety_wit_15.
Axiom proof_of_kosaraju_safety_wit_16 : kosaraju_safety_wit_16.
Axiom proof_of_kosaraju_safety_wit_17 : kosaraju_safety_wit_17.
Axiom proof_of_kosaraju_safety_wit_18 : kosaraju_safety_wit_18.
Axiom proof_of_kosaraju_safety_wit_19 : kosaraju_safety_wit_19.
Axiom proof_of_kosaraju_safety_wit_20 : kosaraju_safety_wit_20.
Axiom proof_of_kosaraju_safety_wit_21 : kosaraju_safety_wit_21.
Axiom proof_of_kosaraju_safety_wit_22 : kosaraju_safety_wit_22.
Axiom proof_of_kosaraju_safety_wit_23 : kosaraju_safety_wit_23.
Axiom proof_of_kosaraju_safety_wit_24 : kosaraju_safety_wit_24.
Axiom proof_of_kosaraju_safety_wit_25 : kosaraju_safety_wit_25.
Axiom proof_of_kosaraju_safety_wit_26 : kosaraju_safety_wit_26.
Axiom proof_of_kosaraju_entail_wit_1 : kosaraju_entail_wit_1.
Axiom proof_of_kosaraju_entail_wit_2 : kosaraju_entail_wit_2.
Axiom proof_of_kosaraju_entail_wit_3 : kosaraju_entail_wit_3.
Axiom proof_of_kosaraju_entail_wit_4 : kosaraju_entail_wit_4.
Axiom proof_of_kosaraju_entail_wit_5 : kosaraju_entail_wit_5.
Axiom proof_of_kosaraju_entail_wit_6 : kosaraju_entail_wit_6.
Axiom proof_of_kosaraju_entail_wit_7 : kosaraju_entail_wit_7.
Axiom proof_of_kosaraju_entail_wit_8_1 : kosaraju_entail_wit_8_1.
Axiom proof_of_kosaraju_entail_wit_8_2 : kosaraju_entail_wit_8_2.
Axiom proof_of_kosaraju_entail_wit_9 : kosaraju_entail_wit_9.
Axiom proof_of_kosaraju_entail_wit_10 : kosaraju_entail_wit_10.
Axiom proof_of_kosaraju_entail_wit_11 : kosaraju_entail_wit_11.
Axiom proof_of_kosaraju_entail_wit_12 : kosaraju_entail_wit_12.
Axiom proof_of_kosaraju_entail_wit_13 : kosaraju_entail_wit_13.
Axiom proof_of_kosaraju_entail_wit_14 : kosaraju_entail_wit_14.
Axiom proof_of_kosaraju_entail_wit_15_1 : kosaraju_entail_wit_15_1.
Axiom proof_of_kosaraju_entail_wit_15_2 : kosaraju_entail_wit_15_2.
Axiom proof_of_kosaraju_entail_wit_16 : kosaraju_entail_wit_16.
Axiom proof_of_kosaraju_return_wit_1 : kosaraju_return_wit_1.
Axiom proof_of_kosaraju_partial_solve_wit_1 : kosaraju_partial_solve_wit_1.
Axiom proof_of_kosaraju_partial_solve_wit_2_pure : kosaraju_partial_solve_wit_2_pure.
Axiom proof_of_kosaraju_partial_solve_wit_2 : kosaraju_partial_solve_wit_2.
Axiom proof_of_kosaraju_partial_solve_wit_3 : kosaraju_partial_solve_wit_3.
Axiom proof_of_kosaraju_partial_solve_wit_4 : kosaraju_partial_solve_wit_4.
Axiom proof_of_kosaraju_partial_solve_wit_5 : kosaraju_partial_solve_wit_5.
Axiom proof_of_kosaraju_partial_solve_wit_6 : kosaraju_partial_solve_wit_6.
Axiom proof_of_kosaraju_partial_solve_wit_7 : kosaraju_partial_solve_wit_7.
Axiom proof_of_kosaraju_partial_solve_wit_8 : kosaraju_partial_solve_wit_8.
Axiom proof_of_kosaraju_partial_solve_wit_9 : kosaraju_partial_solve_wit_9.
Axiom proof_of_kosaraju_partial_solve_wit_10_pure : kosaraju_partial_solve_wit_10_pure.
Axiom proof_of_kosaraju_partial_solve_wit_10 : kosaraju_partial_solve_wit_10.
Axiom proof_of_kosaraju_partial_solve_wit_11 : kosaraju_partial_solve_wit_11.
Axiom proof_of_kosaraju_partial_solve_wit_12_pure : kosaraju_partial_solve_wit_12_pure.
Axiom proof_of_kosaraju_partial_solve_wit_12 : kosaraju_partial_solve_wit_12.
Axiom proof_of_kosaraju_partial_solve_wit_13 : kosaraju_partial_solve_wit_13.
Axiom proof_of_kosaraju_partial_solve_wit_14 : kosaraju_partial_solve_wit_14.
Axiom proof_of_kosaraju_partial_solve_wit_15 : kosaraju_partial_solve_wit_15.
Axiom proof_of_kosaraju_partial_solve_wit_16 : kosaraju_partial_solve_wit_16.
Axiom proof_of_kosaraju_partial_solve_wit_17 : kosaraju_partial_solve_wit_17.
Axiom proof_of_kosaraju_partial_solve_wit_18 : kosaraju_partial_solve_wit_18.
Axiom proof_of_kosaraju_partial_solve_wit_19 : kosaraju_partial_solve_wit_19.
Axiom proof_of_kosaraju_partial_solve_wit_20 : kosaraju_partial_solve_wit_20.
Axiom proof_of_kosaraju_partial_solve_wit_21 : kosaraju_partial_solve_wit_21.
Axiom proof_of_kosaraju_partial_solve_wit_22 : kosaraju_partial_solve_wit_22.
Axiom proof_of_kosaraju_partial_solve_wit_23 : kosaraju_partial_solve_wit_23.
Axiom proof_of_kosaraju_partial_solve_wit_24 : kosaraju_partial_solve_wit_24.
Axiom proof_of_transpose_low_level_spec_entail_high_level_spec : transpose_low_level_spec_entail_high_level_spec.
Axiom proof_of_dfs2_low_level_spec_entail_bind_spec : dfs2_low_level_spec_entail_bind_spec.
Axiom proof_of_dfs2_low_level_spec_entail_phase2_spec : dfs2_low_level_spec_entail_phase2_spec.
Axiom proof_of_dfs2_low_level_spec_entail_high_level_spec : dfs2_low_level_spec_entail_high_level_spec.
Axiom proof_of_dfs1_low_level_spec_entail_bind_spec : dfs1_low_level_spec_entail_bind_spec.
Axiom proof_of_dfs1_low_level_spec_entail_high_level_spec : dfs1_low_level_spec_entail_high_level_spec.

End VC_Correct.
