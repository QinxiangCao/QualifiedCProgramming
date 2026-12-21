From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822 Require Export P2822_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib.
Module Export ProgramPredicates := P2822_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P2822.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * (CT_array (i32) (Some 2001));  * (CT_array (i32) (Some 2001))], i32)%ctype :=
  fun F =>
ALL (initial_coeff: (@list (@list (@option Z)))),
ALL (initial_counts: (@list (@list (@option Z)))),
HoareFun ([i32; i32; i32; i32;  * (CT_array (i32) (Some 2001));  * (CT_array (i32) (Some 2001))], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as limit), ((_ as k), ((_ as choose_mod), (_ as prefix)))))) =>
  (“ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= limit) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= limit) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  (IntArray2.mixed_full choose_mod (limit + 1 ) 2001 initial_coeff )
  **  (IntArray2.mixed_full prefix (limit + 1 ) 2001 initial_counts )))
  (fun '((_ as n), ((_ as m), ((_ as limit), ((_ as k), ((_ as choose_mod), (_ as prefix)))))) retval =>
  (EX (coeff: (@list (@list (@option Z))))  (counts: (@list (@list (@option Z)))) ,
  “ (BinomialRectangleCount n m k retval ) ”
  &&  “ (PascalRectanglePrefix limit k (limit + 1 ) 0 coeff counts ) ”
  &&  (IntArray2.mixed_full choose_mod (limit + 1 ) 2001 coeff )
  **  (IntArray2.mixed_full prefix (limit + 1 ) 2001 counts )))
  F.
End WithCEnv.
End P2822.
Module P2822_query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * (CT_array (i32) (Some 2001))], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list (@option Z))),
ALL (counts: (@list (@list (@option Z)))),
ALL (k: Z),
HoareFun ([i32; i32; i32;  * (CT_array (i32) (Some 2001))], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as limit), (_ as prefix)))) =>
  (“ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= limit) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= limit) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r <= limit)) /\ (0 <= c)) /\ (c <= limit)) -> ((Array2.mixed_def (Znth r counts inhabitant) c ) /\ (BinomialRectangleCount r c k (Array2.mixed_val ((Znth r counts inhabitant)) (c)) ))) ”
  &&  (IntArray2.mixed_full prefix (limit + 1 ) 2001 counts )))
  (fun '((_ as n), ((_ as m), ((_ as limit), (_ as prefix)))) retval =>
  (“ (BinomialRectangleCount n m k retval ) ”
  &&  (IntArray2.mixed_full prefix (limit + 1 ) 2001 counts )))
  F.
End WithCEnv.
End P2822_query.
Module P2822_prepare.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * (CT_array (i32) (Some 2001));  * (CT_array (i32) (Some 2001))], void)%ctype :=
  fun F =>
ALL (initial_coeff: (@list (@list (@option Z)))),
ALL (initial_counts: (@list (@list (@option Z)))),
HoareFun ([i32; i32;  * (CT_array (i32) (Some 2001));  * (CT_array (i32) (Some 2001))], void)%ctype
  (fun '((_ as limit), ((_ as k), ((_ as choose_mod), (_ as prefix)))) =>
  (“ (0 <= limit) ”
  &&  “ (limit <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  (IntArray2.mixed_full choose_mod (limit + 1 ) 2001 initial_coeff )
  **  (IntArray2.mixed_full prefix (limit + 1 ) 2001 initial_counts )))
  (fun '((_ as limit), ((_ as k), ((_ as choose_mod), (_ as prefix)))) (_ : unit) =>
  (EX (coeff: (@list (@list (@option Z))))  (counts: (@list (@list (@option Z)))) ,
  “ (PascalRectanglePrefix limit k (limit + 1 ) 0 coeff counts ) ”
  &&  (IntArray2.mixed_full choose_mod (limit + 1 ) 2001 coeff )
  **  (IntArray2.mixed_full prefix (limit + 1 ) 2001 counts )))
  F.
End WithCEnv.
End P2822_prepare.
End Specs.

Module FnPtrSpec.
Module P2822.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P2822" ) ) Specs.P2822.default.
End WithCEnv.
End P2822.
Module P2822_query.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P2822_query" ) ) Specs.P2822_query.default.
End WithCEnv.
End P2822_query.
Module P2822_prepare.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P2822_prepare" ) ) Specs.P2822_prepare.default.
End WithCEnv.
End P2822_prepare.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
