From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Export kosaraju_rel_c_program.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.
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
Module Export ProgramPredicates := kosaraju_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module kosaraju.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End kosaraju.
Module transpose.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End transpose.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End malloc_int_array.
Module dfs2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition bind_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.bind_spec.
Definition phase2_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.phase2_spec.
Definition high_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.high_level_spec.
Definition low_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.Specs.dfs2.low_level_spec.
End WithCEnv.
End dfs2.
Module dfs1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition bind_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1.bind_spec.
Definition high_level_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1.high_level_spec.
Definition low_level_spec : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.Specs.dfs1.low_level_spec.
End WithCEnv.
End dfs1.
End Specs.

Module FnPtrSpec.
Module kosaraju.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "kosaraju" ) ) Specs.kosaraju.high_level_spec.
End WithCEnv.
End kosaraju.
Module transpose.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "transpose" ) ) Specs.transpose.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "transpose" ) ) Specs.transpose.high_level_spec.
End WithCEnv.
End transpose.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End WithCEnv.
End malloc_int_array.
Module dfs2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition bind_spec : Assertion := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.FnPtrSpec.dfs2.bind_spec.
Definition phase2_spec : Assertion := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.FnPtrSpec.dfs2.phase2_spec.
Definition high_level_spec : Assertion := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.FnPtrSpec.dfs2.high_level_spec.
Definition low_level_spec : Assertion := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_h_program_spec.FnPtrSpec.dfs2.low_level_spec.
End WithCEnv.
End dfs2.
Module dfs1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition bind_spec : Assertion := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.FnPtrSpec.dfs1.bind_spec.
Definition high_level_spec : Assertion := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.FnPtrSpec.dfs1.high_level_spec.
Definition low_level_spec : Assertion := SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.FnPtrSpec.dfs1.low_level_spec.
End WithCEnv.
End dfs1.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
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

End NamedFunctionSpecs.
