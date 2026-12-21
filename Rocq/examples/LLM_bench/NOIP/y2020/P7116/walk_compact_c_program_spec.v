From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7116 Require Export walk_compact_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7116.walk_compact_lib.
Module Export ProgramPredicates := walk_compact_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module total_steps.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i64;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (ws: (@list Z)),
ALL (ds: (@list Z)),
ALL (ms: (@list Z)),
HoareFun ([i32; i32;  * i64;  * i32;  * i32], i64)%ctype
  (fun '((_ as n), ((_ as k), ((_ as width), ((_ as dimension), (_ as movement))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 10) ”
  &&  “ (((@Zlength Z) (ws)) = k) ”
  &&  “ (((@Zlength Z) (ds)) = n) ”
  &&  “ (((@Zlength Z) (ms)) = n) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < k)) -> ((1 <= ((@Znth Z) (a) (ws) (0))) /\ (((@Znth Z) (a) (ws) (0)) <= 1000000000))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < n)) -> (((1 <= ((@Znth Z) (a) (ds) (0))) /\ (((@Znth Z) (a) (ds) (0)) <= k)) /\ ((((@Znth Z) (a) (ms) (0)) = (-1)) \/ (((@Znth Z) (a) (ms) (0)) = 1)))) ”
  &&  (Int64Array.full width k ws )
  **  (IntArray.full dimension n ds )
  **  (IntArray.full movement n ms )
  **  (Int64Array.undef_full ( &( "factorial_inverse" ) ) 13 )))
  (fun '((_ as n), ((_ as k), ((_ as width), ((_ as dimension), (_ as movement))))) retval =>
  (“ (WalkSpec ws ds ms n retval ) ”
  &&  (Int64Array.full width k ws )
  **  (IntArray.full dimension n ds )
  **  (IntArray.full movement n ms )
  **  (Int64Array.undef_full ( &( "factorial_inverse" ) ) 13 )))
  F.
End WithCEnv.
End total_steps.
Module sum_products.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i64;  * i64; i64], i64)%ctype :=
  fun F =>
ALL (cs: (@list Z)),
ALL (bs: (@list Z)),
ALL (fi: (@list Z)),
HoareFun ([i32;  * i64;  * i64; i64], i64)%ctype
  (fun '((_ as k), ((_ as constant), ((_ as decrease), (_ as last)))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 10) ”
  &&  “ (0 <= last) ”
  &&  “ (last <= 1000000000) ”
  &&  “ (((@Zlength Z) (cs)) = 10) ”
  &&  “ (((@Zlength Z) (bs)) = 10) ”
  &&  “ (((@Zlength Z) (fi)) = (k + 2 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < k)) -> ((((1 <= ((@Znth Z) (a) (cs) (0))) /\ (((@Znth Z) (a) (cs) (0)) <= 1000000000)) /\ (0 <= ((@Znth Z) (a) (bs) (0)))) /\ (((@Znth Z) (a) (bs) (0)) <= 500000))) ”
  &&  “ (FactorialInverses fi (k + 2 ) ) ”
  &&  (Int64Array.full constant 10 cs )
  **  (Int64Array.full decrease 10 bs )
  **  (Int64Array.full ( &( "factorial_inverse" ) ) (k + 2 ) fi )
  **  (Int64Array.undef_seg ( &( "factorial_inverse" ) ) (k + 2 ) 13 )))
  (fun '((_ as k), ((_ as constant), ((_ as decrease), (_ as last)))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (retval = (mod_normalize ((affine_sum (cs) (bs) (k) (last))))) ”
  &&  (Int64Array.full constant 10 cs )
  **  (Int64Array.full decrease 10 bs )
  **  (Int64Array.full ( &( "factorial_inverse" ) ) (k + 2 ) fi )
  **  (Int64Array.undef_seg ( &( "factorial_inverse" ) ) (k + 2 ) 13 )))
  F.
End WithCEnv.
End sum_products.
Module mod_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
ALL (b0: Z),
ALL (e0: Z),
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as base), (_ as exponent)) =>
  (“ (base = b0) ”
  &&  “ (exponent = e0) ”
  &&  “ (0 <= base) ”
  &&  “ (base < 1000000007) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= (1000000007 - 2 )) ”
  &&  emp))
  (fun '((_ as base), (_ as exponent)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (retval = (power_mod (b0) (e0))) ”
  &&  emp))
  F.
End WithCEnv.
End mod_power.
End Specs.

Module FnPtrSpec.
Module total_steps.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "total_steps" ) ) Specs.total_steps.default.
End WithCEnv.
End total_steps.
Module sum_products.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sum_products" ) ) Specs.sum_products.default.
End WithCEnv.
End sum_products.
Module mod_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "mod_power" ) ) Specs.mod_power.default.
End WithCEnv.
End mod_power.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
