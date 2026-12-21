From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2312 Require Export equation_fast_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2312.equation_fast_lib.
Module Export ProgramPredicates := equation_fast_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module equation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "EquationBigInt"; i32; i32;  * i32;  * struct "EquationBigInt";  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (cs: (@list Z)),
ALL (r0: (@list Z)),
ALL (sc0: (@list Z)),
ALL (cl0: (@list Z)),
ALL (roots0: (@list Z)),
ALL (a0: (@list Z)),
ALL (l0: Z),
ALL (s0: Z),
HoareFun ([ *  * struct "EquationBigInt"; i32; i32;  * i32;  * struct "EquationBigInt";  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as coefficients), ((_ as n), ((_ as m), ((_ as residues), ((_ as acc), ((_ as roots), ((_ as small_coefficients), (_ as classes)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000) ”
  &&  “ (((@Zlength Z) (ps)) = (n + 1 )) ”
  &&  “ (EquationFastPre cs n m ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> (((-(Z.pow (10) (10000))) <= (Znth k cs 0)) /\ ((Znth k cs 0) <= (Z.pow (10) (10000))))) ”
  &&  (PtrArray.full coefficients (n + 1 ) ps )
  **  (EquationCoefficientObjects ps cs 0 (n + 1 ) )
  **  (IntArray.full residues 101 r0 )
  **  (IntArray.full small_coefficients 101 sc0 )
  **  (IntArray.full classes 101 cl0 )
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> s0)
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> l0)
  **  (IntArray.full &(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 a0 )
  **  (IntArray.full roots m roots0 )))
  (fun '((_ as coefficients), ((_ as n), ((_ as m), ((_ as residues), ((_ as acc), ((_ as roots), ((_ as small_coefficients), (_ as classes)))))))) retval =>
  (EX (rs: (@list Z))  (ss: (@list Z))  (cl: (@list Z))  (a: (@list Z))  (alen: Z)  (asign: Z)  (out: (@list Z)) ,
  “ (0 <= retval) ”
  &&  “ (retval <= m) ”
  &&  “ (EquationSpec cs m retval ((@sublist Z) (0) (retval) (out)) ) ”
  &&  (PtrArray.full coefficients (n + 1 ) ps )
  **  (EquationCoefficientObjects ps cs 0 (n + 1 ) )
  **  (IntArray.full residues 101 rs )
  **  (IntArray.full small_coefficients 101 ss )
  **  (IntArray.full classes 101 cl )
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> asign)
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> alen)
  **  (IntArray.full &(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 a )
  **  (IntArray.full roots m out )))
  F.
End WithCEnv.
End equation.
Module equation_exact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "EquationBigInt"; i32; i32;  * struct "EquationBigInt"], i32)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (cs: (@list Z)),
ALL (a0: (@list Z)),
ALL (l0: Z),
ALL (s0: Z),
HoareFun ([ *  * struct "EquationBigInt"; i32; i32;  * struct "EquationBigInt"], i32)%ctype
  (fun '((_ as coefficients), ((_ as n), ((_ as x), (_ as acc)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 1000000) ”
  &&  “ (((@Zlength Z) (ps)) = (n + 1 )) ”
  &&  “ (EquationFastPre cs n x ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j <= n)) -> (((-(Z.pow (10) (10000))) <= (Znth j cs 0)) /\ ((Znth j cs 0) <= (Z.pow (10) (10000))))) ”
  &&  (PtrArray.full coefficients (n + 1 ) ps )
  **  (EquationCoefficientObjects ps cs 0 (n + 1 ) )
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> s0)
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> l0)
  **  (IntArray.full &(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 a0 )))
  (fun '((_ as coefficients), ((_ as n), ((_ as x), (_ as acc)))) retval =>
  (EX (a: (@list Z))  (alen: Z)  (asign: Z) ,
  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) <-> ((EquationPolynomial (cs) (x)) = 0)) ”
  &&  “ (EquationObjectRep a alen asign (EquationPolynomial (cs) (x)) ) ”
  &&  (PtrArray.full coefficients (n + 1 ) ps )
  **  (EquationCoefficientObjects ps cs 0 (n + 1 ) )
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> asign)
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> alen)
  **  (IntArray.full &(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 a )))
  F.
End WithCEnv.
End equation_exact.
Module equation_compare.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "EquationBigInt";  * struct "EquationBigInt"], i32)%ctype :=
  fun F =>
ALL (aa: (@list Z)),
ALL (bb: (@list Z)),
ALL (a_len: Z),
ALL (b_len: Z),
ALL (asign: Z),
ALL (bsign: Z),
ALL (av: Z),
ALL (bv: Z),
HoareFun ([ * struct "EquationBigInt";  * struct "EquationBigInt"], i32)%ctype
  (fun '((_ as acc), (_ as number)) =>
  (“ (1 <= a_len) ”
  &&  “ (a_len <= 10608) ”
  &&  “ (1 <= b_len) ”
  &&  “ (b_len <= 10001) ”
  &&  “ (EquationObjectRep aa a_len asign av ) ”
  &&  “ (EquationObjectRep bb b_len bsign bv ) ”
  &&  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> asign)
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> a_len)
  **  (IntArray.full &(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 aa )
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> bsign)
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> b_len)
  **  (IntArray.full &(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 bb )))
  (fun '((_ as acc), (_ as number)) retval =>
  (“ ((-1) <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 0) <-> ((Z.abs (av)) = (Z.abs (bv)))) ”
  &&  “ ((retval = 1) <-> ((Z.abs (av)) > (Z.abs (bv)))) ”
  &&  “ ((retval = (-1)) <-> ((Z.abs (av)) < (Z.abs (bv)))) ”
  &&  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> asign)
  **  ((&(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> a_len)
  **  (IntArray.full &(((RE_const (acc) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 aa )
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> bsign)
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> b_len)
  **  (IntArray.full &(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 bb )))
  F.
End WithCEnv.
End equation_compare.
Module equation_modulus.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "EquationBigInt"; i32], i32)%ctype :=
  fun F =>
ALL (ds: (@list Z)),
ALL (len: Z),
ALL (sgn: Z),
HoareFun ([ * struct "EquationBigInt"; i32], i32)%ctype
  (fun '((_ as number), (_ as first)) =>
  (“ (10007 <= first) ”
  &&  “ (first <= 1000003) ”
  &&  “ ((first % ( 2 ) ) = 1) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 10001) ”
  &&  “ (EquationObjectRep ds len sgn (EquationObjectValue (sgn) (((@sublist Z) (0) (len) (ds)))) ) ”
  &&  “ (0 < (Z.abs ((EquationObjectValue (sgn) (((@sublist Z) (0) (len) (ds))))))) ”
  &&  “ ((Z.abs ((EquationObjectValue (sgn) (((@sublist Z) (0) (len) (ds)))))) <= (Z.pow (10) (10000))) ”
  &&  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> sgn)
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> len)
  **  (IntArray.full &(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 ds )))
  (fun '((_ as number), (_ as first)) retval =>
  (“ (first <= retval) ”
  &&  “ (retval <= 1999999) ”
  &&  “ ((retval % ( 2 ) ) = 1) ”
  &&  “ (prime retval ) ”
  &&  “ (((EquationObjectValue (sgn) (((@sublist Z) (0) (len) (ds)))) % ( retval ) ) <> 0) ”
  &&  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> sgn)
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> len)
  **  (IntArray.full &(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 ds )))
  F.
End WithCEnv.
End equation_modulus.
Module equation_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun p =>
  (“ (10007 <= p) ”
  &&  “ (p <= 2000000) ”
  &&  “ ((p % ( 2 ) ) = 1) ”
  &&  emp))
  (fun p retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) <-> (prime p )) ”
  &&  emp))
  F.
End WithCEnv.
End equation_prime.
Module equation_mod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "EquationBigInt"; i32], i32)%ctype :=
  fun F =>
ALL (ds: (@list Z)),
ALL (len: Z),
ALL (sgn: Z),
ALL (v: Z),
HoareFun ([ * struct "EquationBigInt"; i32], i32)%ctype
  (fun '((_ as number), (_ as modulus)) =>
  (“ (10007 <= modulus) ”
  &&  “ (modulus <= 2000000) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 10001) ”
  &&  “ (EquationObjectRep ds len sgn v ) ”
  &&  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> sgn)
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> len)
  **  (IntArray.full &(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 ds )))
  (fun '((_ as number), (_ as modulus)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (retval = ((decimal_value (((@sublist Z) (0) (len) (ds)))) % ( modulus ) )) ”
  &&  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "sign")) # Int  |-> sgn)
  **  ((&(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "length")) # Int  |-> len)
  **  (IntArray.full &(((RE_const (number) (FET_struct "EquationBigInt"))) ->ₛ "digits") 10610 ds )))
  F.
End WithCEnv.
End equation_mod.
End Specs.

Module FnPtrSpec.
Module equation.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "equation" ) ) Specs.equation.default.
End WithCEnv.
End equation.
Module equation_exact.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "equation_exact" ) ) Specs.equation_exact.default.
End WithCEnv.
End equation_exact.
Module equation_compare.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "equation_compare" ) ) Specs.equation_compare.default.
End WithCEnv.
End equation_compare.
Module equation_modulus.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "equation_modulus" ) ) Specs.equation_modulus.default.
End WithCEnv.
End equation_modulus.
Module equation_prime.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "equation_prime" ) ) Specs.equation_prime.default.
End WithCEnv.
End equation_prime.
Module equation_mod.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "equation_mod" ) ) Specs.equation_mod.default.
End WithCEnv.
End equation_mod.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutEquationBigInt : @RecordLayoutEquationBigInt CEnv equation_fast_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
