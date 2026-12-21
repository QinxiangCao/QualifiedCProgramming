From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P046_1243B2_character_swap_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P046_1243B2_character_swap_lib.
Module Export ProgramPredicates := P046_1243B2_character_swap_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (source: (@list Z)),
ALL (target: (@list Z)),
HoareFun ([ * i8;  * i8; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as s), ((_ as t), ((_ as n), ((_ as oi), (_ as oj))))) =>
  (“ (Pre source target ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i source 0)) /\ ((Znth i source 0) <= 122))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i target 0)) /\ ((Znth i target 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (target)) = n) ”
  &&  (CharArray.full s n source )
  **  (CharArray.full t n target )
  **  (IntArray.undef_full oi (2 * n ) )
  **  (IntArray.undef_full oj (2 * n ) )))
  (fun '((_ as s), ((_ as t), ((_ as n), ((_ as oi), (_ as oj))))) retval =>
(orp
  (EX (out: (@option (@list (Z * Z))))  (ops: (@list (Z * Z)))  (is: (@list Z))  (js: (@list Z)) ,
  “ (Spec source target out ) ”
  &&  “ (out = ((@Some (@list (Z * Z))) (ops))) ”
  &&  “ (retval = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= (2 * n )) ”
  &&  “ (((@Zlength Z) (is)) = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength Z) (js)) = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < ((@Zlength (Z * Z)) (ops)))) -> (((Znth q is 0) = (((@fst Z Z) ((Znth q ops inhabitant))) + 1 )) /\ ((Znth q js 0) = (((@snd Z Z) ((Znth q ops inhabitant))) + 1 )))) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.full oi ((@Zlength (Z * Z)) (ops)) is )
  **  (IntArray.undef_seg oi ((@Zlength (Z * Z)) (ops)) (2 * n ) )
  **  (IntArray.full oj ((@Zlength (Z * Z)) (ops)) js )
  **  (IntArray.undef_seg oj ((@Zlength (Z * Z)) (ops)) (2 * n ) ))
  (EX (out_2: (@option (@list (Z * Z))))  (oi_cells: (@list (@option Z)))  (oj_cells: (@list (@option Z))) ,
  “ (Spec source target out_2 ) ”
  &&  “ (out_2 = (@None (@list (Z * Z)))) ”
  &&  “ (retval = (-1)) ”
  &&  (CharArray.full_shape s n )
  **  (CharArray.full_shape t n )
  **  (IntArray.mixed_full oi (2 * n ) oi_cells )
  **  (IntArray.mixed_full oj (2 * n ) oj_cells ))))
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
