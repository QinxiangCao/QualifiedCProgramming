From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P010_412A_poster_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P010_412A_poster_lib.
Module Export ProgramPredicates := P010_412A_poster_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32;  * (CT_array (i8) (Some 8))], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (cursor: Z),
ALL (text: (@list Z)),
ALL (out_before: (@list (@list Z))),
HoareFun ([ * i8; i32; i32;  * (CT_array (i8) (Some 8))], i32)%ctype
  (fun '((_ as s), ((_ as n), ((_ as k), (_ as out)))) =>
  (“ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((65 <= (Znth i text 0)) /\ ((Znth i text 0) <= 90)) \/ ((48 <= (Znth i text 0)) /\ ((Znth i text 0) <= 57))) \/ ((Znth i text 0) = 46)) \/ ((Znth i text 0) = 33)) \/ ((Znth i text 0) = 44)) \/ ((Znth i text 0) = 63))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (k = cursor) ”
  &&  “ (((@Zlength (@list Z)) (out_before)) = (3 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (3 * n ))) -> (((@Zlength Z) ((Znth i out_before inhabitant))) = 8)) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_before )))
  (fun '((_ as s), ((_ as n), ((_ as k), (_ as out)))) retval =>
  (EX (out_spec: (@list (Z * Z)))  (out_after: (@list (@list Z))) ,
  “ (Spec cursor text out_spec ) ”
  &&  “ (SolverOutputBridge (3 * n ) out_spec retval out_before out_after ) ”
  &&  (CharArray.full s n text )
  **  (CharArray2.full out (3 * n ) 8 out_after )))
  F.
End WithCEnv.
End solver.
Module write_print.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i8], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
HoareFun ([ * i8; i8], void)%ctype
  (fun '((_ as dst), (_ as ch)) =>
  (“ (((@Zlength Z) (before)) = 8) ”
  &&  (CharArray.full dst 8 before )))
  (fun '((_ as dst), (_ as ch)) (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge (PrintAction (ch)) before after ) ”
  &&  (CharArray.full dst 8 after )))
  F.
End WithCEnv.
End write_print.
Module write_right.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
HoareFun ([ * i8], void)%ctype
  (fun dst =>
  (“ (((@Zlength Z) (before)) = 8) ”
  &&  (CharArray.full dst 8 before )))
  (fun dst (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge RightAction before after ) ”
  &&  (CharArray.full dst 8 after )))
  F.
End WithCEnv.
End write_right.
Module write_left.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
HoareFun ([ * i8], void)%ctype
  (fun dst =>
  (“ (((@Zlength Z) (before)) = 8) ”
  &&  (CharArray.full dst 8 before )))
  (fun dst (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = 8) ”
  &&  “ (ActionSlotBridge LeftAction before after ) ”
  &&  (CharArray.full dst 8 after )))
  F.
End WithCEnv.
End write_left.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module write_print.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "write_print" ) ) Specs.write_print.default.
End WithCEnv.
End write_print.
Module write_right.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "write_right" ) ) Specs.write_right.default.
End WithCEnv.
End write_right.
Module write_left.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "write_left" ) ) Specs.write_left.default.
End WithCEnv.
End write_left.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
