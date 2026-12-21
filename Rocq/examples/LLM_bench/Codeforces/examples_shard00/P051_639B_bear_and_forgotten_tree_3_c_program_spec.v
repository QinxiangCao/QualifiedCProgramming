From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P051_639B_bear_and_forgotten_tree_3_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P051_639B_bear_and_forgotten_tree_3_lib.
Module Export ProgramPredicates := P051_639B_bear_and_forgotten_tree_3_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as d), ((_ as h), ((_ as eu), (_ as ev))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= h) ”
  &&  “ (h <= d) ”
  &&  “ (d <= (n - 1 )) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) )))
  (fun '((_ as n), ((_ as d), ((_ as h), ((_ as eu), (_ as ev))))) retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ (Spec n d h (@None (@list (Z * Z))) ) ”
  &&  (IntArray.undef_full eu (n - 1 ) )
  **  (IntArray.undef_full ev (n - 1 ) ))
  (EX (edges: (@list (Z * Z)))  (eu_data: (@list Z))  (ev_data: (@list Z)) ,
  “ (Spec n d h ((@Some (@list (Z * Z))) (edges)) ) ”
  &&  “ (retval = ((@Zlength (Z * Z)) (edges))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (edges)))) -> (((Znth i eu_data 0) = ((@fst Z Z) ((Znth i edges inhabitant)))) /\ ((Znth i ev_data 0) = ((@snd Z Z) ((Znth i edges inhabitant)))))) ”
  &&  (IntArray.full eu ((@Zlength (Z * Z)) (edges)) eu_data )
  **  (IntArray.full ev ((@Zlength (Z * Z)) (edges)) ev_data ))))
  F.
End WithCEnv.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
