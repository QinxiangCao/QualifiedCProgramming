From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P032_1561C_deep_down_below_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.
Module Export ProgramPredicates := P032_1561C_deep_down_below_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (caves: (@list (@list Z))),
ALL (requirements: (@list Z)),
ALL (gains: (@list Z)),
HoareFun ([ * i64;  * i64; i32], i64)%ctype
  (fun '((_ as req), ((_ as gain), (_ as n))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 < ((@Zlength Z) ((Znth i caves inhabitant)))) /\ (((@Zlength Z) ((Znth i caves inhabitant))) <= 100000))) ”
  &&  “ (((@Zlength Z) ((concat (caves)))) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) ((concat (caves)))))) -> ((1 <= (Znth k (concat (caves)) 0)) /\ ((Znth k (concat (caves)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (caves))) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (CaveSummaryBridge caves requirements gains ) ”
  &&  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )))
  (fun '((_ as req), ((_ as gain), (_ as n))) retval =>
  (EX (req_after: (@list Z))  (gain_after: (@list Z)) ,
  “ (Spec caves retval ) ”
  &&  “ (((@Zlength Z) (req_after)) = n) ”
  &&  “ (((@Zlength Z) (gain_after)) = n) ”
  &&  (Int64Array.full req n req_after )
  **  (Int64Array.full gain n gain_after )))
  F.
End WithCEnv.
End solver.
Module sort_caves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32], void)%ctype :=
  fun F =>
ALL (requirements: (@list Z)),
ALL (gains: (@list Z)),
HoareFun ([ * i64;  * i64; i32], void)%ctype
  (fun '((_ as req), ((_ as gain), (_ as n))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )))
  (fun '((_ as req), ((_ as gain), (_ as n))) (_ : unit) =>
  (EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (increasing requirements_after ) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )))
  F.
End WithCEnv.
End sort_caves.
Module sift_caves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32; i32], void)%ctype :=
  fun F =>
ALL (requirements: (@list Z)),
ALL (gains: (@list Z)),
ALL (n: Z),
HoareFun ([ * i64;  * i64; i32; i32], void)%ctype
  (fun '((_ as req), ((_ as gain), ((_ as root), (_ as hi)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (requirements)) = n) ”
  &&  “ (((@Zlength Z) (gains)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (HeapOrderedExceptAtFrom requirements root hi root ) ”
  &&  (Int64Array.full req n requirements )
  **  (Int64Array.full gain n gains )))
  (fun '((_ as req), ((_ as gain), ((_ as root), (_ as hi)))) (_ : unit) =>
  (EX (requirements_after: (@list Z))  (gains_after: (@list Z)) ,
  “ (((@Zlength Z) (requirements_after)) = n) ”
  &&  “ (((@Zlength Z) (gains_after)) = n) ”
  &&  “ (ParallelPermutation requirements gains requirements_after gains_after ) ”
  &&  “ (HeapParentsFrom requirements_after root hi ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (requirements_after)) = ((@sublist Z) ((hi + 1 )) (n) (requirements))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (gains_after)) = ((@sublist Z) ((hi + 1 )) (n) (gains))) ”
  &&  (Int64Array.full req n requirements_after )
  **  (Int64Array.full gain n gains_after )))
  F.
End WithCEnv.
End sift_caves.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module sort_caves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_caves" ) ) Specs.sort_caves.default.
End WithCEnv.
End sort_caves.
Module sift_caves.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sift_caves" ) ) Specs.sift_caves.default.
End WithCEnv.
End sift_caves.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
