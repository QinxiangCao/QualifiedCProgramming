From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Export dfs1_c_program.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_h_program_spec.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_lib.
Module Export ProgramPredicates := dfs1_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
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
