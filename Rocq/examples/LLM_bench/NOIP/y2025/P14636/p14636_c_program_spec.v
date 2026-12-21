From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Export p14636_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14636.p14636_lib.
Module Export ProgramPredicates := p14636_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module sale_count.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (original: (@list Z)),
ALL (oldfac: (@list Z)),
ALL (oldinv: (@list Z)),
ALL (oldpower: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as m), ((_ as a), ((_ as fac), ((_ as invfac), (_ as power)))))) =>
  (“ forall (v : Z), (((0 <= v) /\ (v < n)) -> ((1 <= ((@Znth Z) (v) (original) (0))) /\ (((@Znth Z) (v) (original) (0)) <= 1000000000))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 5000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= ((2 * n ) - 1 )) ”
  &&  (IntArray.full a n original )
  **  (IntArray.full fac (n + 1 ) oldfac )
  **  (IntArray.full invfac (n + 1 ) oldinv )
  **  (IntArray.full power (n + 1 ) oldpower )))
  (fun '((_ as n), ((_ as m), ((_ as a), ((_ as fac), ((_ as invfac), (_ as power)))))) retval =>
  (EX (values: (@list Z))  (fs: (@list Z))  (gs: (@list Z))  (ps: (@list Z)) ,
  “ (Permutation original values ) ”
  &&  “ (optimal_pricing_count original m retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full fac (n + 1 ) fs )
  **  (IntArray.full invfac (n + 1 ) gs )
  **  (IntArray.full power (n + 1 ) ps )))
  F.
End WithCEnv.
End sale_count.
Module sale_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
ALL (b: Z),
ALL (e: Z),
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as base), (_ as exponent)) =>
  (“ (base = b) ”
  &&  “ (exponent = e) ”
  &&  “ (0 <= base) ”
  &&  “ (base < 998244353) ”
  &&  “ (0 <= exponent) ”
  &&  “ (exponent <= 998244351) ”
  &&  emp))
  (fun '((_ as base), (_ as exponent)) retval =>
  (“ (retval = (sale_modpow (b) (e))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 998244353) ”
  &&  emp))
  F.
End WithCEnv.
End sale_power.
End Specs.

Module FnPtrSpec.
Module sale_count.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sale_count" ) ) Specs.sale_count.default.
End WithCEnv.
End sale_count.
Module sale_power.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sale_power" ) ) Specs.sale_power.default.
End WithCEnv.
End sale_power.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
