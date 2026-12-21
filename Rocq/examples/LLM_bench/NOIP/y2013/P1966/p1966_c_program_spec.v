From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1966 Require Export p1966_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1966.p1966_lib.
Module Export ProgramPredicates := p1966_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module matchsticks.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (first_values: (@list Z)),
ALL (second_values: (@list Z)),
ALL (initial_first_order: (@list Z)),
ALL (initial_second_order: (@list Z)),
ALL (initial_paired: (@list Z)),
ALL (initial_scratch: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32;  * i32; i32], i32)%ctype
  (fun '((_ as first), ((_ as second), ((_ as first_order), ((_ as second_order), ((_ as paired), ((_ as scratch), (_ as count))))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (initial_first_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_second_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_paired)) = count) ”
  &&  “ (((@Zlength Z) (initial_scratch)) = count) ”
  &&  “ (IndexValues initial_first_order count ) ”
  &&  “ (IndexValues initial_second_order count ) ”
  &&  “ (IndexValues initial_paired count ) ”
  &&  “ (IndexValues initial_scratch count ) ”
  &&  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count initial_first_order )
  **  (IntArray.full second_order count initial_second_order )
  **  (IntArray.full paired count initial_paired )
  **  (IntArray.full scratch count initial_scratch )))
  (fun '((_ as first), ((_ as second), ((_ as first_order), ((_ as second_order), ((_ as paired), ((_ as scratch), (_ as count))))))) retval =>
  (EX (first_indices: (@list Z))  (second_indices: (@list Z))  (paired_values: (@list Z))  (scratch_values: (@list Z)) ,
  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (((@Zlength Z) (second_indices)) = count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (IndexValues second_indices count ) ”
  &&  “ (IndexValues paired_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (RankPairing first_values second_values paired_values ) ”
  &&  “ (MinimumMatchstickSwapsModulo first_values second_values retval ) ”
  &&  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )))
  F.
End WithCEnv.
End matchsticks.
Module build_identity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as order), (_ as count)) =>
  (“ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (before)) = count) ”
  &&  “ (IndexValues before count ) ”
  &&  (IntArray.full order count before )))
  (fun '((_ as order), (_ as count)) (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IdentityPrefix after count ) ”
  &&  (IntArray.full order count after )))
  F.
End WithCEnv.
End build_identity.
Module sort_count.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (key_values: (@list Z)),
ALL (original_order: (@list Z)),
ALL (original_scratch: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as keys), ((_ as order), ((_ as scratch), ((_ as count), ((_ as begin), (_ as finish)))))) =>
  (“ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (((@Zlength Z) (original_scratch)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (IndexValues original_order count ) ”
  &&  “ (IndexValues original_scratch count ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )))
  (fun '((_ as keys), ((_ as order), ((_ as scratch), ((_ as count), ((_ as begin), (_ as finish)))))) retval =>
  (EX (order_values: (@list Z))  (scratch_values: (@list Z)) ,
  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortResult key_values original_order order_values begin finish ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 99999997) ”
  &&  “ (retval = ((SliceInversions (key_values) (original_order) (begin) (finish)) % ( 99999997 ) )) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )))
  F.
End WithCEnv.
End sort_count.
End Specs.

Module FnPtrSpec.
Module matchsticks.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "matchsticks" ) ) Specs.matchsticks.default.
End WithCEnv.
End matchsticks.
Module build_identity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_identity" ) ) Specs.build_identity.default.
End WithCEnv.
End build_identity.
Module sort_count.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_count" ) ) Specs.sort_count.default.
End WithCEnv.
End sort_count.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
