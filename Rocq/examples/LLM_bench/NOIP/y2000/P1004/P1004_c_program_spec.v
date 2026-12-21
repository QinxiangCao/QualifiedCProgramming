From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Export P1004_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib.
Module Export ProgramPredicates := P1004_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P1004.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (CT_array (i32) (Some 9));  * (CT_array ((CT_array (i32) (Some 10))) (Some 10))], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
ALL (initial: (@list (@list (@list Z)))),
HoareFun ([i32;  * (CT_array (i32) (Some 9));  * (CT_array ((CT_array (i32) (Some 10))) (Some 10))], i32)%ctype
  (fun '((_ as n), ((_ as grid), (_ as dp))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 initial )))
  (fun '((_ as n), ((_ as grid), (_ as dp))) retval =>
  (EX (table: (@list (@list (@list Z)))) ,
  “ (TwoPathMaximum n (GridEntries (n) (rows)) n n n n retval ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )))
  F.
End WithCEnv.
End P1004.
End Specs.

Module FnPtrSpec.
Module P1004.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P1004" ) ) Specs.P1004.default.
End WithCEnv.
End P1004.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
