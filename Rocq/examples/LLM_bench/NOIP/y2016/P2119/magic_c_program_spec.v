From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2119 Require Export magic_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2119.magic_lib.
Module Export ProgramPredicates := magic_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module magic_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i64;  * i64;  * i64;  * i64], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i64;  * i64;  * i64;  * i64], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as values), ((_ as frequency), ((_ as role_a), ((_ as role_b), ((_ as role_c), (_ as role_d)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 15000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 40000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= ((@Znth Z) (i) (xs) (0))) /\ (((@Znth Z) (i) (xs) (0)) <= n))) ”
  &&  “ (Pre n m xs ) ”
  &&  (IntArray.full values m xs )
  **  (IntArray.undef_full frequency (n + 1 ) )
  **  (Int64Array.undef_full role_a (n + 1 ) )
  **  (Int64Array.undef_full role_b (n + 1 ) )
  **  (Int64Array.undef_full role_c (n + 1 ) )
  **  (Int64Array.undef_full role_d (n + 1 ) )))
  (fun '((_ as n), ((_ as m), ((_ as values), ((_ as frequency), ((_ as role_a), ((_ as role_b), ((_ as role_c), (_ as role_d)))))))) (_ : unit) =>
  (EX (f: (@list Z))  (aa: (@list Z))  (bb: (@list Z))  (cc: (@list Z))  (dd: (@list Z)) ,
  “ (Spec xs aa bb cc dd ) ”
  &&  (IntArray.full values m xs )
  **  (IntArray.full frequency (n + 1 ) f )
  **  (Int64Array.full role_a (n + 1 ) aa )
  **  (Int64Array.full role_b (n + 1 ) bb )
  **  (Int64Array.full role_c (n + 1 ) cc )
  **  (Int64Array.full role_d (n + 1 ) dd )))
  F.
End WithCEnv.
End magic_array.
End Specs.

Module FnPtrSpec.
Module magic_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "magic_array" ) ) Specs.magic_array.default.
End WithCEnv.
End magic_array.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
