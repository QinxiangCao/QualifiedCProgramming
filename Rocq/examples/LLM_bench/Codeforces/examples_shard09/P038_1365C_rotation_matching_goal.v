From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (b: (@list Z)),
HoareFun ([ * i32;  * i32; i32;  * i32], i32)%ctype
  (fun '((_ as pa), ((_ as pb), ((_ as n), (_ as cnt)))) =>
  (EX (pa_spec: (@list Z))  (pb_spec: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n))) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (((@Zlength Z) (pa_spec)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pb_spec)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i))) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.undef_full cnt n )))
  (fun '((_ as pa), ((_ as pb), ((_ as n), (_ as cnt)))) retval =>
  (EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z)) ,
  “ (Spec a b retval ) ”
  &&  “ (((@Zlength Z) (pa_spec_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pb_spec_2)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec_2 0) = i) /\ ((Znth (Znth i b 0) pb_spec_2 0) = i))) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full_shape cnt n )))
  F.
End solver.
Module memset.
Definition default : naive_C_Rules.Spec ([ * void; i32; u32],  * void)%ctype :=
  fun F =>
HoareFun ([ * void; i32; u32],  * void)%ctype
  (fun '((_ as dst), ((_ as c), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (c = 0) ”
  &&  (UCharArray.undef_full dst n )))
  (fun '((_ as dst), ((_ as c), (_ as n))) retval =>
  (“ (retval = dst) ”
  &&  (UCharArray.full dst n ((@repeat_Z Z) (0) (n)) )))
  F.
End memset.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module memset.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End memset.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (UCharArray.undef_full cnt (sizeof(INT) * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )),
  ((( &( "v" ) )) # Int  |->_)
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n ((@repeat_Z Z) (0) (n)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full cnt n counts )
|--
  “ (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth v pa_spec 0) - (Znth v pb_spec 0) )) ”
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full cnt n counts )
|--
  “ (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth v pa_spec 0) - (Znth v pb_spec 0) )) ”
).

Definition solver_safety_wit_3_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full cnt n counts )
|--
  “ (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_3_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full cnt n counts )
|--
  “ ((INT_MIN) <= ((Znth v pa_spec 0) - (Znth v pb_spec 0) )) ”
.

Definition solver_safety_wit_4 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  ((( &( "shift" ) )) # Int  |-> ((Znth v pa_spec 0) - (Znth v pb_spec 0) ))
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full cnt n counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  ((( &( "shift" ) )) # Int  |-> ((Znth v pa_spec 0) - (Znth v pb_spec 0) ))
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full cnt n counts )
|--
  “ ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n )) ”
.

Definition solver_safety_wit_6 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (((Znth shift counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth shift counts 0) + 1 )) ”
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (((Znth shift counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth shift counts 0) + 1 )) ”
).

Definition solver_safety_wit_6_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (((Znth shift counts 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_6_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ ((INT_MIN) <= ((Znth shift counts 0) + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n ((@replace_Znth Z) (shift) (((Znth shift counts 0) + 1 )) (counts)) )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ ((v + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (v + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n ((@replace_Znth Z) (shift) (((Znth shift counts 0) + 1 )) (counts)) )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "best" ) )) # Int  |-> (Znth s counts 0))
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "best" ) )) # Int  |-> (Znth s counts 0))
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
  **  ((( &( "pa" ) )) # Ptr  |-> pa)
  **  ((( &( "pb" ) )) # Ptr  |-> pb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cnt" ) )) # Ptr  |-> cnt)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.undef_full cnt n )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n))) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (aligned_4 cnt ) ”
  &&  “ (((@Zlength Z) (pa_spec_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pb_spec_2)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec_2 0) = i) /\ ((Znth (Znth i b 0) pb_spec_2 0) = i))) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (UCharArray.undef_full cnt (sizeof(INT) * n ) )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (IntArray.undef_full cnt n )
|--
  “ (aligned_4 cnt ) ”
  &&  (UCharArray.undef_full cnt (sizeof(INT) * n ) )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (IntArray.undef_full cnt n )
|--
  “ (aligned_4 cnt ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH9 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (IntArray.undef_full cnt n )
|--
  (UCharArray.undef_full cnt (sizeof(INT) * n ) )
.

Definition solver_entail_wit_2 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (UCharArray.full cnt (sizeof(INT) * n ) ((@repeat_Z Z) (0) ((sizeof(INT) * n ))) )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n))) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (aligned_4 cnt ) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n ((@repeat_Z Z) (0) (n)) )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (UCharArray.full cnt (sizeof(INT) * n ) ((@repeat_Z Z) (0) ((sizeof(INT) * n ))) )
|--
  “ (PositionTable b pb_spec n ) ”
  &&  “ (PositionTable a pa_spec n ) ”
  &&  (IntArray.full cnt n ((@repeat_Z Z) (0) (n)) )
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (UCharArray.full cnt (sizeof(INT) * n ) ((@repeat_Z Z) (0) ((sizeof(INT) * n ))) )
|--
  “ (PositionTable b pb_spec n ) ”
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (UCharArray.full cnt (sizeof(INT) * n ) ((@repeat_Z Z) (0) ((sizeof(INT) * n ))) )
|--
  “ (PositionTable a pa_spec n ) ”
.

Definition solver_entail_wit_2_split_goal_spatial :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (UCharArray.full cnt (sizeof(INT) * n ) ((@repeat_Z Z) (0) ((sizeof(INT) * n ))) )
|--
  (IntArray.full cnt n ((@repeat_Z Z) (0) (n)) )
.

Definition solver_entail_wit_3 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n ((@repeat_Z Z) (0) (n)) )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z))  (counts: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n 1 counts ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n counts )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )),
  TT && emp 
|--
  “ (RotationTallyPrefix pa_spec pb_spec n 1 ((@repeat_Z Z) (0) (n)) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )),
  (RotationTallyPrefix pa_spec pb_spec n 1 ((@repeat_Z Z) (0) (n)) )
.

Definition solver_entail_wit_4_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full cnt n counts )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (0 <= (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n )) ”
  &&  “ ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) < n) ”
  &&  “ ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) = ((((Znth v pa_spec_2 0) - (Znth v pb_spec_2 0) ) + n ) % ( n ) )) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n v counts_2 ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n counts_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  TT && emp 
|--
  “ ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) )) ”
  &&  “ (0 <= (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n )) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (0 <= (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ))
.

Definition solver_entail_wit_4_2 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) >= 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full cnt n counts )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (0 <= ((Znth v pa_spec 0) - (Znth v pb_spec 0) )) ”
  &&  “ (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < n) ”
  &&  “ (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) = ((((Znth v pa_spec_2 0) - (Znth v pb_spec_2 0) ) + n ) % ( n ) )) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n v counts_2 ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n counts_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) >= 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  TT && emp 
|--
  “ (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) )) ”
  &&  “ (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < n) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) >= 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))
.

Definition solver_entail_wit_4_2_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) >= 0)) (PreH2 : (v <= n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (1 <= v)) (PreH9 : (v <= (n + 1 ))) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (((Znth v pa_spec 0) - (Znth v pb_spec 0) ) < n)
.

Definition solver_entail_wit_5 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n ((@replace_Znth Z) (shift) (((Znth shift counts 0) + 1 )) (counts)) )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= (v + 1 )) ”
  &&  “ ((v + 1 ) <= (n + 1 )) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (v + 1 ) counts_2 ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n counts_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  TT && emp 
|--
  “ (RotationTallyPrefix pa_spec pb_spec n (v + 1 ) ((@replace_Znth Z) (shift) (((Znth shift counts 0) + 1 )) (counts)) ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (RotationTallyPrefix pa_spec pb_spec n (v + 1 ) ((@replace_Znth Z) (shift) (((Znth shift counts 0) + 1 )) (counts)) )
.

Definition solver_entail_wit_6 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1 ) counts_2 ) ”
  &&  “ (CountPrefixMaximum counts_2 0 0 ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n counts_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  TT && emp 
|--
  “ (CountPrefixMaximum counts 0 0 ) ”
  &&  “ (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (CountPrefixMaximum counts 0 0 )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v > n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )
.

Definition solver_entail_wit_7_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (0 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= n) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1 ) counts_2 ) ”
  &&  “ (CountPrefixMaximum counts_2 (s + 1 ) (Znth s counts 0) ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n counts_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  TT && emp 
|--
  “ (CountPrefixMaximum counts (s + 1 ) (Znth s counts 0) ) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (CountPrefixMaximum counts (s + 1 ) (Znth s counts 0) )
.

Definition solver_entail_wit_7_2 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z))  (counts_2: (@list Z)) ,
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (0 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= n) ”
  &&  “ (PositionTable a pa_spec_2 n ) ”
  &&  “ (PositionTable b pb_spec_2 n ) ”
  &&  “ (RotationTallyPrefix pa_spec_2 pb_spec_2 n (n + 1 ) counts_2 ) ”
  &&  “ (CountPrefixMaximum counts_2 (s + 1 ) best ) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full cnt n counts_2 )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  TT && emp 
|--
  “ (CountPrefixMaximum counts (s + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) <= best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (CountPrefixMaximum counts (s + 1 ) best )
.

Definition solver_return_wit_1 :=
(
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s >= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  EX (pa_spec_2: (@list Z))  (pb_spec_2: (@list Z)) ,
  “ (Spec a b best ) ”
  &&  “ (((@Zlength Z) (pa_spec_2)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pb_spec_2)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec_2 0) = i) /\ ((Znth (Znth i b 0) pb_spec_2 0) = i))) ”
  &&  (IntArray.full pa (n + 1 ) pa_spec_2 )
  **  (IntArray.full pb (n + 1 ) pb_spec_2 )
  **  (IntArray.full_shape cnt n )
) \/
(
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s >= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i))) ”
  &&  “ (((@Zlength Z) (pb_spec)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pa_spec)) = (n + 1 )) ”
  &&  “ (Spec a b best ) ”
  &&  (IntArray.full_shape cnt n )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s >= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i))) ”
.

Definition solver_return_wit_1_split_goal_2 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s >= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
|--
  “ (((@Zlength Z) (pb_spec)) = (n + 1 )) ”
.

Definition solver_return_wit_1_split_goal_3 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s >= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
|--
  “ (((@Zlength Z) (pa_spec)) = (n + 1 )) ”
.

Definition solver_return_wit_1_split_goal_4 :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s >= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
|--
  “ (Spec a b best ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (a: (@list Z)) (b: (@list Z)) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s >= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
|--
  (IntArray.full_shape cnt n )
.

Definition solver_partial_solve_wit_1 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z))  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n)))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n)))) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (aligned_4 cnt )) (PreH9 : (((@Zlength Z) (pa_spec)) = (n + 1 ))) (PreH10 : (((@Zlength Z) (pb_spec)) = (n + 1 ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i)))),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (UCharArray.undef_full cnt (sizeof(INT) * n ) )
|--
  “ (0 <= (sizeof(INT) * n )) ”
  &&  “ (0 = 0) ”
  &&  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i a 0)) /\ ((Znth i a 0) <= n))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i b 0)) /\ ((Znth i b 0) <= n))) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (aligned_4 cnt ) ”
  &&  “ (((@Zlength Z) (pa_spec)) = (n + 1 )) ”
  &&  “ (((@Zlength Z) (pb_spec)) = (n + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (Znth i a 0) pa_spec 0) = i) /\ ((Znth (Znth i b 0) pb_spec 0) = i))) ”
  &&  (UCharArray.undef_full cnt (sizeof(INT) * n ) )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
.

Definition solver_partial_solve_wit_2 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  “ (v <= n) ”
  &&  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (PositionTable a pa_spec n ) ”
  &&  “ (PositionTable b pb_spec n ) ”
  &&  “ (RotationTallyPrefix pa_spec pb_spec n v counts ) ”
  &&  (((pa + (v * sizeof(INT)))) # Int  |-> (Znth v pa_spec 0))
  **  (IntArray.missing_i pa v 0 (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
.

Definition solver_partial_solve_wit_3 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z)  (PreH1 : (v <= n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (1 <= v)) (PreH8 : (v <= (n + 1 ))) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  “ (v <= n) ”
  &&  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= (n + 1 )) ”
  &&  “ (PositionTable a pa_spec n ) ”
  &&  “ (PositionTable b pb_spec n ) ”
  &&  “ (RotationTallyPrefix pa_spec pb_spec n v counts ) ”
  &&  (((pb + (v * sizeof(INT)))) # Int  |-> (Znth v pb_spec 0))
  **  (IntArray.missing_i pb v 0 (n + 1 ) pb_spec )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full cnt n counts )
.

Definition solver_partial_solve_wit_4 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (0 <= shift) ”
  &&  “ (shift < n) ”
  &&  “ (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) )) ”
  &&  “ (PositionTable a pa_spec n ) ”
  &&  “ (PositionTable b pb_spec n ) ”
  &&  “ (RotationTallyPrefix pa_spec pb_spec n v counts ) ”
  &&  (((cnt + (shift * sizeof(INT)))) # Int  |-> (Znth shift counts 0))
  **  (IntArray.missing_i cnt shift 0 n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
.

Definition solver_partial_solve_wit_5 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (v: Z) (shift: Z)  (PreH1 : (Pre a b )) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Z) (a)))) (PreH5 : (((@Zlength Z) (b)) = n)) (PreH6 : (1 <= v)) (PreH7 : (v <= n)) (PreH8 : (0 <= shift)) (PreH9 : (shift < n)) (PreH10 : (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) ))) (PreH11 : (PositionTable a pa_spec n )) (PreH12 : (PositionTable b pb_spec n )) (PreH13 : (RotationTallyPrefix pa_spec pb_spec n v counts )),
  (IntArray.full cnt n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (1 <= v) ”
  &&  “ (v <= n) ”
  &&  “ (0 <= shift) ”
  &&  “ (shift < n) ”
  &&  “ (shift = ((((Znth v pa_spec 0) - (Znth v pb_spec 0) ) + n ) % ( n ) )) ”
  &&  “ (PositionTable a pa_spec n ) ”
  &&  “ (PositionTable b pb_spec n ) ”
  &&  “ (RotationTallyPrefix pa_spec pb_spec n v counts ) ”
  &&  (((cnt + (shift * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cnt shift 0 n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
.

Definition solver_partial_solve_wit_6 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : (s < n)) (PreH2 : (Pre a b )) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Z) (a)))) (PreH6 : (((@Zlength Z) (b)) = n)) (PreH7 : (0 <= s)) (PreH8 : (s <= n)) (PreH9 : (PositionTable a pa_spec n )) (PreH10 : (PositionTable b pb_spec n )) (PreH11 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH12 : (CountPrefixMaximum counts s best )),
  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
  **  (IntArray.full cnt n counts )
|--
  “ (s < n) ”
  &&  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (PositionTable a pa_spec n ) ”
  &&  “ (PositionTable b pb_spec n ) ”
  &&  “ (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts ) ”
  &&  “ (CountPrefixMaximum counts s best ) ”
  &&  (((cnt + (s * sizeof(INT)))) # Int  |-> (Znth s counts 0))
  **  (IntArray.missing_i cnt s 0 n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
.

Definition solver_partial_solve_wit_7 :=
forall (a: (@list Z)) (b: (@list Z)) (pa: Z) (pb: Z) (n: Z) (cnt: Z) (pa_spec: (@list Z)) (pb_spec: (@list Z)) (counts: (@list Z)) (s: Z) (best: Z)  (PreH1 : ((Znth s counts 0) > best)) (PreH2 : (s < n)) (PreH3 : (Pre a b )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (a)))) (PreH7 : (((@Zlength Z) (b)) = n)) (PreH8 : (0 <= s)) (PreH9 : (s <= n)) (PreH10 : (PositionTable a pa_spec n )) (PreH11 : (PositionTable b pb_spec n )) (PreH12 : (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts )) (PreH13 : (CountPrefixMaximum counts s best )),
  (IntArray.full cnt n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
|--
  “ ((Znth s counts 0) > best) ”
  &&  “ (s < n) ”
  &&  “ (Pre a b ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (a))) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= n) ”
  &&  “ (PositionTable a pa_spec n ) ”
  &&  “ (PositionTable b pb_spec n ) ”
  &&  “ (RotationTallyPrefix pa_spec pb_spec n (n + 1 ) counts ) ”
  &&  “ (CountPrefixMaximum counts s best ) ”
  &&  (((cnt + (s * sizeof(INT)))) # Int  |-> (Znth s counts 0))
  **  (IntArray.missing_i cnt s 0 n counts )
  **  (IntArray.full pa (n + 1 ) pa_spec )
  **  (IntArray.full pb (n + 1 ) pb_spec )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
