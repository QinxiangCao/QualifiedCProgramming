From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P052_1168A_increasing_by_modulo_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib.
Module Export ProgramPredicates := P052_1168A_increasing_by_modulo_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (modulus: Z),
ALL (values: (@list Z)),
ALL (n_before: Z),
ALL (m_before: Z),
ALL (a_before: Z),
HoareFun ([i32; i32;  * i32], i32)%ctype
  (fun '((_ as nn), ((_ as mm), (_ as input))) =>
  (“ (1 <= modulus) ”
  &&  “ (modulus <= 300000) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) < modulus))) ”
  &&  “ (nn = ((@Zlength Z) (values))) ”
  &&  “ (mm = modulus) ”
  &&  (IntArray.full input nn values )
  **  ((( &( "n" ) )) # Int  |-> n_before)
  **  ((( &( "m" ) )) # Int  |-> m_before)
  **  ((( &( "a" ) )) # Ptr  |-> a_before)))
  (fun '((_ as nn), ((_ as mm), (_ as input))) retval =>
  (“ (Spec modulus values retval ) ”
  &&  (IntArray.full input nn values )
  **  ((( &( "n" ) )) # Int  |-> nn)
  **  ((( &( "m" ) )) # Int  |-> mm)
  **  ((( &( "a" ) )) # Ptr  |-> 0)))
  F.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
ALL (nv: Z),
ALL (mv: Z),
ALL (arr: Z),
ALL (values: (@list Z)),
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (1 <= mv) ”
  &&  “ (mv <= 300000) ”
  &&  “ (1 <= nv) ”
  &&  “ (nv <= 300000) ”
  &&  “ (0 <= x) ”
  &&  “ (x < mv) ”
  &&  “ (((@Zlength Z) (values)) = nv) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < nv)) -> ((0 <= (Znth j values 0)) /\ ((Znth j values 0) < mv))) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "a" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr nv values )))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval <> 0) <-> (Feasible mv values x )) ”
  &&  ((( &( "n" ) )) # Int  |-> nv)
  **  ((( &( "m" ) )) # Int  |-> mv)
  **  ((( &( "a" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr nv values )))
  F.
End WithCEnv.
End feasible.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module feasible.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "feasible" ) ) Specs.feasible.default.
End WithCEnv.
End feasible.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
