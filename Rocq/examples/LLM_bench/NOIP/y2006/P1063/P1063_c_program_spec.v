From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1063 Require Export P1063_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1063.P1063_lib.
Module Export ProgramPredicates := P1063_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module max_necklace_energy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * (CT_array (i32) (Some 200))], i32)%ctype :=
  fun F =>
ALL (labels: (@list Z)),
ALL (initial: (@list (@list Z))),
HoareFun ([i32;  * i32;  * (CT_array (i32) (Some 200))], i32)%ctype
  (fun '((_ as n), ((_ as heads), (_ as energy))) =>
  (“ (4 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@Forall Z) (Z.le (1)) labels ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) labels ) ”
  &&  “ forall (i : Z), forall (v : Z), ((((0 <= i) /\ (i < n)) /\ (NecklacePlan labels n i ((i + n ) - 1 ) v )) -> (v <= 2100000000)) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 initial )))
  (fun '((_ as n), ((_ as heads), (_ as energy))) retval =>
  (EX (final: (@list (@list Z))) ,
  “ (NecklaceAnswer labels n retval ) ”
  &&  (IntArray.full heads n labels )
  **  (IntArray2.full energy 200 200 final )))
  F.
End WithCEnv.
End max_necklace_energy.
End Specs.

Module FnPtrSpec.
Module max_necklace_energy.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "max_necklace_energy" ) ) Specs.max_necklace_energy.default.
End WithCEnv.
End max_necklace_energy.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
