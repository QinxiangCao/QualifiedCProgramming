From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P080_1316E_team_building_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_lib.
Module Export ProgramPredicates := P080_1316E_team_building_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i32;  * i64; i32; i32; i32;  * i64;  * i64], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (aud: (@list Z)),
ALL (skill: (@list (@list Z))),
ALL (order_values: (@list Z)),
HoareFun ([ * i64;  * i32;  * i64; i32; i32; i32;  * i64;  * i64], i64)%ctype
  (fun '((_ as audience), ((_ as order), ((_ as s), ((_ as n), ((_ as p), ((_ as k), ((_ as dp), (_ as ndp)))))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i aud 0)) /\ ((Znth i aud 0) <= 1000000000))) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= 7) ”
  &&  “ (1 <= k) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < (n * p ))) -> ((1 <= (Znth idx (concat (skill)) 0)) /\ ((Znth idx (concat (skill)) 0) <= 1000000000))) ”
  &&  “ (Pre k aud skill ) ”
  &&  “ (n = ((@Zlength Z) (aud))) ”
  &&  “ (p = ((@Zlength Z) ((Znth 0 skill inhabitant)))) ”
  &&  “ (((@Zlength Z) (order_values)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i order_values 0) = i)) ”
  &&  (Int64Array.full audience n aud )
  **  (IntArray.full order n order_values )
  **  (Int64Array.full s (n * p ) (concat (skill)) )
  **  (Int64Array.full_shape dp 128 )
  **  (Int64Array.full_shape ndp 128 )))
  (fun '((_ as audience), ((_ as order), ((_ as s), ((_ as n), ((_ as p), ((_ as k), ((_ as dp), (_ as ndp)))))))) retval =>
  (EX (aud_after: (@list Z))  (order_after: (@list Z)) ,
  “ (Spec k aud skill retval ) ”
  &&  “ (((@Zlength Z) (aud_after)) = n) ”
  &&  “ (((@Zlength Z) (order_after)) = n) ”
  &&  (Int64Array.full audience n aud_after )
  **  (IntArray.full order n order_after )
  **  (Int64Array.full s (n * p ) (concat (skill)) )
  **  (Int64Array.full_shape dp 128 )
  **  (Int64Array.full_shape ndp 128 )))
  F.
End WithCEnv.
End solver.
Module sort_people.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i32; i32], void)%ctype :=
  fun F =>
ALL (audience_values: (@list Z)),
ALL (order_values: (@list Z)),
HoareFun ([ * i64;  * i32; i32], void)%ctype
  (fun '((_ as audience), ((_ as order), (_ as n))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (audience_values)) = n) ”
  &&  “ (((@Zlength Z) (order_values)) = n) ”
  &&  (Int64Array.full audience n audience_values )
  **  (IntArray.full order n order_values )))
  (fun '((_ as audience), ((_ as order), (_ as n))) (_ : unit) =>
  (EX (audience_after: (@list Z))  (order_after: (@list Z)) ,
  “ (((@Zlength Z) (audience_after)) = n) ”
  &&  “ (((@Zlength Z) (order_after)) = n) ”
  &&  “ (PeoplePermutation audience_values order_values audience_after order_after ) ”
  &&  “ (increasing audience_after ) ”
  &&  (Int64Array.full audience n audience_after )
  **  (IntArray.full order n order_after )))
  F.
End WithCEnv.
End sort_people.
Module sift_people.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (audience_values: (@list Z)),
ALL (order_values: (@list Z)),
ALL (n: Z),
HoareFun ([ * i64;  * i32; i32; i32], void)%ctype
  (fun '((_ as audience), ((_ as order), ((_ as root), (_ as hi)))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (audience_values)) = n) ”
  &&  “ (((@Zlength Z) (order_values)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= hi) ”
  &&  “ (hi < n) ”
  &&  “ (PeopleHeapOrderedExceptAt audience_values root hi root ) ”
  &&  (Int64Array.full audience n audience_values )
  **  (IntArray.full order n order_values )))
  (fun '((_ as audience), ((_ as order), ((_ as root), (_ as hi)))) (_ : unit) =>
  (EX (audience_after: (@list Z))  (order_after: (@list Z)) ,
  “ (((@Zlength Z) (audience_after)) = n) ”
  &&  “ (((@Zlength Z) (order_after)) = n) ”
  &&  “ (PeoplePermutation audience_values order_values audience_after order_after ) ”
  &&  “ (PeopleHeapParentsFrom audience_after root hi ) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (audience_after)) = ((@sublist Z) ((hi + 1 )) (n) (audience_values))) ”
  &&  “ (((@sublist Z) ((hi + 1 )) (n) (order_after)) = ((@sublist Z) ((hi + 1 )) (n) (order_values))) ”
  &&  (Int64Array.full audience n audience_after )
  **  (IntArray.full order n order_after )))
  F.
End WithCEnv.
End sift_people.
Module popcount.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([u32], i32)%ctype :=
  fun F =>
HoareFun ([u32], i32)%ctype
  (fun v =>
  (“ (0 <= v) ”
  &&  “ (v < 128) ”
  &&  emp))
  (fun v retval =>
  (“ (BitCount v retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 7) ”
  &&  emp))
  F.
End WithCEnv.
End popcount.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module sort_people.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_people" ) ) Specs.sort_people.default.
End WithCEnv.
End sort_people.
Module sift_people.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sift_people" ) ) Specs.sift_people.default.
End WithCEnv.
End sift_people.
Module popcount.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "popcount" ) ) Specs.popcount.default.
End WithCEnv.
End popcount.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
