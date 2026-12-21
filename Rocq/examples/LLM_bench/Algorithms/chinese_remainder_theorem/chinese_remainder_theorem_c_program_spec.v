From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem Require Export chinese_remainder_theorem_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.chinese_remainder_theorem.chinese_remainder_theorem_lib.
Module Export ProgramPredicates := chinese_remainder_theorem_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module chinese_remainder_theorem.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (remainders_l: (@list Z)),
ALL (moduli_l: (@list Z)),
HoareFun ([i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as remainders), (_ as moduli))) =>
  (“ (n = ((@Zlength Z) (moduli_l))) ”
  &&  “ (((@Zlength Z) (remainders_l)) = ((@Zlength Z) (moduli_l))) ”
  &&  “ (1 <= ((@Zlength Z) (moduli_l))) ”
  &&  “ ((@Forall Z) (Z.le (1)) moduli_l ) ”
  &&  “ ((@Forall Z) (Z.le (0)) remainders_l ) ”
  &&  “ ((@Forall2 Z Z) Z.lt remainders_l moduli_l ) ”
  &&  “ forall (j : Z), forall (k : Z), ((((0 <= j) /\ (j < k)) /\ (k < ((@Zlength Z) (moduli_l)))) -> ((Zgcd (((@Znth Z) (j) (moduli_l) (0))) (((@Znth Z) (k) (moduli_l) (0)))) = 1)) ”
  &&  “ (1 <= (CRTProduct (moduli_l))) ”
  &&  “ ((CRTProduct (moduli_l)) <= 46340) ”
  &&  (IntArray.full remainders n remainders_l )
  **  (IntArray.full moduli n moduli_l )))
  (fun '((_ as n), ((_ as remainders), (_ as moduli))) retval =>
  (“ (CanonicalCRTSolution remainders_l moduli_l retval ) ”
  &&  (IntArray.full remainders n remainders_l )
  **  (IntArray.full moduli n moduli_l )))
  F.
End WithCEnv.
End chinese_remainder_theorem.
Module exgcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  F.
End WithCEnv.
End exgcd.
End Specs.

Module FnPtrSpec.
Module chinese_remainder_theorem.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "chinese_remainder_theorem" ) ) Specs.chinese_remainder_theorem.default.
End WithCEnv.
End chinese_remainder_theorem.
Module exgcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "exgcd" ) ) Specs.exgcd.default.
End WithCEnv.
End exgcd.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
