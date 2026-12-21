From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem Require Export extended_chinese_remainder_theorem_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.modular_mul.modular_mul_lib.
Require Import SimpleC.EE.LLM_bench.Algorithms.extended_chinese_remainder_theorem.extended_chinese_remainder_theorem_lib.
Module Export ProgramPredicates := extended_chinese_remainder_theorem_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module extended_chinese_remainder_theorem.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (residue_values: (@list Z)),
ALL (modulus_values: (@list Z)),
HoareFun ([i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as residues), ((_ as moduli), (_ as combined_modulus)))) =>
  (“ (1 <= n) ”
  &&  “ ((@Forall Z) (Z.lt (0)) modulus_values ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) modulus_values ) ”
  &&  “ ((@Forall Z) (Z.le (0)) residue_values ) ”
  &&  “ ((@Forall2 Z Z) Z.lt residue_values modulus_values ) ”
  &&  “ forall (count : Z), (((1 <= count) /\ (count <= n)) -> ((CRTLCMPrefix (modulus_values) (count)) <= INT_MAX)) ”
  &&  “ forall (index : Z), (((1 <= index) /\ (index < n)) -> ((2 * (((@Znth Z) (index) (modulus_values) (0)) ÷ (Zgcd ((CRTLCMPrefix (modulus_values) (index))) (((@Znth Z) (index) (modulus_values) (0)))) ) ) <= INT_MAX)) ”
  &&  “ (ExtendedCRTSystemCompatible residue_values modulus_values n ) ”
  &&  (IntArray.full residues n residue_values )
  **  (IntArray.full moduli n modulus_values )
  **  ((combined_modulus) # Int  |->_)))
  (fun '((_ as n), ((_ as residues), ((_ as moduli), (_ as combined_modulus)))) retval =>
  (EX (combined_modulus_v: Z) ,
  “ (ExtendedCRTSystemResult residue_values modulus_values n retval combined_modulus_v ) ”
  &&  ((combined_modulus) # Int  |-> combined_modulus_v)
  **  (IntArray.full residues n residue_values )
  **  (IntArray.full moduli n modulus_values )))
  F.
End WithCEnv.
End extended_chinese_remainder_theorem.
Module modular_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as modulus))) =>
  (“ ((0 - modulus ) < a) ”
  &&  “ (a < modulus) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (0 < modulus) ”
  &&  “ ((modulus * 2 ) <= INT_MAX) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as modulus))) retval =>
  (“ (ModularMul a b modulus retval ) ”
  &&  emp))
  F.
End WithCEnv.
End modular_mul.
Module exgcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (0 < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (0 < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
(orp
  (EX (x_v: Z)  (y_v: Z) ,
  “ (0 < retval) ”
  &&  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = retval) ”
  &&  “ ((Zabs (x_v)) <= (b ÷ retval )) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v))
  (EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (0 < retval) ”
  &&  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = retval) ”
  &&  “ ((Zabs (x_v_2)) <= (b ÷ retval )) ”
  &&  “ ((a % ( b ) ) = 0) ”
  &&  “ (x_v_2 = 0) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2))))
  F.
End WithCEnv.
End exgcd.
End Specs.

Module FnPtrSpec.
Module extended_chinese_remainder_theorem.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "extended_chinese_remainder_theorem" ) ) Specs.extended_chinese_remainder_theorem.default.
End WithCEnv.
End extended_chinese_remainder_theorem.
Module modular_mul.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_mul" ) ) Specs.modular_mul.default.
End WithCEnv.
End modular_mul.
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
