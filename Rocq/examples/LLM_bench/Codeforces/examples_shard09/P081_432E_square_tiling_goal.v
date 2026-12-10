From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P081_432E_square_tiling_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i8], void)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i8], void)%ctype
  (fun '((_ as n), ((_ as m), (_ as g))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  (CharArray.full_shape g (n * m ) )))
  (fun '((_ as n), ((_ as m), (_ as g))) (_ : unit) =>
  (EX (out: (@list (@list Z))) ,
  “ (Spec n m out ) ”
  &&  (CharArray.full g (n * m ) ((@concat Z) (out)) )))
  F.
End solver.
Module can_place.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32; i32; i32; i8], i32)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
HoareFun ([ * i8; i32; i32; i32; i32; i32; i8], i32)%ctype
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as s), (_ as c))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as s), (_ as c))))))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (CanPlace flat n m i j s c ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))
  (“ (retval = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))))
  F.
End can_place.
Module cell_colour.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32; i32; i8], i8)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
HoareFun ([ * i8; i32; i32; i32; i32; i8], i8)%ctype
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as left_override)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as left_override)))))) retval =>
  (“ (LeastLegalColor flat n m i j left_override retval ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  F.
End cell_colour.
Module conflicts.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32; i32; i32; i8; i8], i32)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
HoareFun ([ * i8; i32; i32; i32; i32; i8; i8], i32)%ctype
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as c), (_ as left_override))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )))
  (fun '((_ as g), ((_ as n), ((_ as m), ((_ as i), ((_ as j), ((_ as c), (_ as left_override))))))) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))
  (“ (retval = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat ))))
  F.
End conflicts.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module can_place.
Definition default : Assertion :=
  func_ptr_spec ( &( "can_place" ) ) Specs.can_place.default.
End can_place.
Module cell_colour.
Definition default : Assertion :=
  func_ptr_spec ( &( "cell_colour" ) ) Specs.cell_colour.default.
End cell_colour.
Module conflicts.
Definition default : Assertion :=
  func_ptr_spec ( &( "conflicts" ) ) Specs.conflicts.default.
End conflicts.
End FnPtrSpec.

(*----- Function conflicts -----*)

Definition conflicts_safety_wit_1 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH2 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH4 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (0 <= left_override)) (PreH16 : (left_override <= 90)) (PreH17 : (((@Zlength Z) (flat)) = (n * m ))) (PreH18 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_2 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (i > 0)) (PreH2 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH5 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (0 <= left_override)) (PreH17 : (left_override <= 90)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((i - 1 ) * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * m ) + j )) ”
.

Definition conflicts_safety_wit_3 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (i > 0)) (PreH2 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH5 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (0 <= left_override)) (PreH17 : (left_override <= 90)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((i - 1 ) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * m )) ”
.

Definition conflicts_safety_wit_4 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (i > 0)) (PreH2 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH5 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (0 <= left_override)) (PreH17 : (left_override <= 90)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition conflicts_safety_wit_5 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (i > 0)) (PreH2 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH5 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (0 <= left_override)) (PreH17 : (left_override <= 90)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_6 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + j ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_7 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH2 : (i > 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition conflicts_safety_wit_8 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (i <= 0)) (PreH2 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH5 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (0 <= left_override)) (PreH17 : (left_override <= 90)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition conflicts_safety_wit_9 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (i <= 0)) (PreH2 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH5 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (0 <= left_override)) (PreH17 : (left_override <= 90)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_10 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH2 : (i > 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_11 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (i <= 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((i + 1 ) * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + 1 ) * m ) + j )) ”
.

Definition conflicts_safety_wit_12 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i + 1 ) * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + 1 ) * m ) + j )) ”
.

Definition conflicts_safety_wit_13 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (i <= 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((i + 1 ) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + 1 ) * m )) ”
.

Definition conflicts_safety_wit_14 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i + 1 ) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + 1 ) * m )) ”
.

Definition conflicts_safety_wit_15 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (i <= 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition conflicts_safety_wit_16 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition conflicts_safety_wit_17 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_18 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (i <= 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_19 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_20 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_21 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition conflicts_safety_wit_22 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition conflicts_safety_wit_23 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (i <= 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition conflicts_safety_wit_24 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition conflicts_safety_wit_25 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_26 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (i <= 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_27 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_28 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_29 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) + 1 )) ”
.

Definition conflicts_safety_wit_30 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((i * m ) + j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) + 1 )) ”
.

Definition conflicts_safety_wit_31 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) + 1 )) ”
.

Definition conflicts_safety_wit_32 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) + 1 )) ”
.

Definition conflicts_safety_wit_33 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_34 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_35 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_36 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_37 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_38 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_39 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_40 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_41 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_42 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_43 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_44 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_45 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_46 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_47 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_48 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_49 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) >= m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_50 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) >= m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_51 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) >= m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_52 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) >= m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_53 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_54 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_55 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_56 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_57 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_58 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_59 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_60 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_61 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_62 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_63 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_64 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_65 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_66 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_67 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_68 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_69 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_70 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_71 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_72 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_73 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_74 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_75 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_76 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_77 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_78 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_79 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_80 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_81 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_82 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_83 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_84 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_85 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((((i * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i * m ) + j ) - 1 )) ”
.

Definition conflicts_safety_wit_86 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition conflicts_safety_wit_87 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition conflicts_safety_wit_88 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_89 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_90 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_91 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_92 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_93 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_94 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_95 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_96 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_97 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_98 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_99 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_100 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_101 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_102 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_103 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  ((( &( "left" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_104 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "left" ) )) # Char  |-> (signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_105 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_106 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_107 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_108 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_109 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_110 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_111 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_112 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition conflicts_safety_wit_113 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_114 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_115 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_116 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_117 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_118 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_119 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_120 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_121 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_122 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_123 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_124 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_125 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_126 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_127 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_128 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_129 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_130 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_131 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_132 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_133 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_134 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_135 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_safety_wit_136 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition conflicts_entail_wit_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (0 <= left_override)) (PreH12 : (left_override <= 90)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (0 <= left_override)) (PreH12 : (left_override <= 90)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  emp
).

Definition conflicts_entail_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (0 <= left_override)) (PreH12 : (left_override <= 90)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )),
  ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))
.

Definition conflicts_entail_wit_1_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (0 <= left_override)) (PreH12 : (left_override <= 90)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )),
  (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))
.

Definition conflicts_entail_wit_1_split_goal_3 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (0 <= left_override)) (PreH12 : (left_override <= 90)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )),
  (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))
.

Definition conflicts_entail_wit_1_split_goal_4 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (0 <= left_override)) (PreH12 : (left_override <= 90)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )),
  ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))
.

Definition conflicts_return_wit_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_2 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_2_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_3 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_3_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_4 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_4_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_5 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_5_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_6 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_6_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_7 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_7_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_8 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_8_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_9 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_9_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_10 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_10_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_11 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_11_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_12 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_12_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_13 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_13_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_14 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_14_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_15 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_15_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_16 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c 0 )) ”
  &&  emp
).

Definition conflicts_return_wit_16_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) <> c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c 0 ))
.

Definition conflicts_return_wit_17 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_17_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_18 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_18_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_19 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_19_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_20 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_20_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_21 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_21_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_22 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_22_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_23 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_23_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_24 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((NeighborConflict flat n m i j c left_override )) ”
  &&  emp
).

Definition conflicts_return_wit_24_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override <> c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  ~((NeighborConflict flat n m i j c left_override ))
.

Definition conflicts_return_wit_25 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_25_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_26 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_26_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_27 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_27_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_28 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_28_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_29 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_29_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_30 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_30_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_31 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_31_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_32 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_32_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (j <= 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_33 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_33_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_34 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_34_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_35 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_35_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_36 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_36_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_37 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_37_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_38 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_38_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_39 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_39_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_40 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_40_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((j + 1 ) >= m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_41 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_41_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_42 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_42_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_43 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_43_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_44 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_44_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((i + 1 ) >= n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_45 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_45_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_46 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_46_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_47 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c c ) ”
  &&  emp
).

Definition conflicts_return_wit_47_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = c)) (PreH2 : (left_override <> 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c c )
.

Definition conflicts_return_wit_48 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c 0 ) ”
  &&  emp
).

Definition conflicts_return_wit_48_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((signed_last_nbits ((Znth (((i * m ) + j ) - 1 ) flat 0)) (8)) = c)) (PreH2 : (left_override = 0)) (PreH3 : (j > 0)) (PreH4 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH5 : ((j + 1 ) < m)) (PreH6 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : ((i + 1 ) < n)) (PreH8 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH9 : (i > 0)) (PreH10 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH12 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH13 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100)) (PreH16 : (1 <= m)) (PreH17 : (m <= 100)) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (0 <= j)) (PreH21 : (j < m)) (PreH22 : (65 <= c)) (PreH23 : (c <= 90)) (PreH24 : (0 <= left_override)) (PreH25 : (left_override <= 90)) (PreH26 : (((@Zlength Z) (flat)) = (n * m ))) (PreH27 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c 0 )
.

Definition conflicts_return_wit_49 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  emp
).

Definition conflicts_return_wit_49_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c left_override )
.

Definition conflicts_return_wit_50 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  emp
).

Definition conflicts_return_wit_50_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((i + 1 ) >= n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c left_override )
.

Definition conflicts_return_wit_51 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  emp
).

Definition conflicts_return_wit_51_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c left_override )
.

Definition conflicts_return_wit_52 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  emp
).

Definition conflicts_return_wit_52_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i * m ) + j ) + 1 ) flat 0) = c)) (PreH2 : ((j + 1 ) < m)) (PreH3 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : ((i + 1 ) < n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c left_override )
.

Definition conflicts_return_wit_53 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  emp
).

Definition conflicts_return_wit_53_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c left_override )
.

Definition conflicts_return_wit_54 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  emp
).

Definition conflicts_return_wit_54_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i + 1 ) * m ) + j ) flat 0) = c)) (PreH2 : ((i + 1 ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c left_override )
.

Definition conflicts_return_wit_55 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + j ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + j ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NeighborConflict flat n m i j c left_override ) ”
  &&  emp
).

Definition conflicts_return_wit_55_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + j ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  (NeighborConflict flat n m i j c left_override )
.

Definition conflicts_partial_solve_wit_1 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (i > 0)) (PreH2 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH3 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH5 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (0 <= left_override)) (PreH17 : (left_override <= 90)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i - 1 ) * m ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth (((i - 1 ) * m ) + j ) flat 0))
  **  (CharArray.missing_i g (((i - 1 ) * m ) + j ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_2 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((i + 1 ) < n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i + 1 ) * m ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth (((i + 1 ) * m ) + j ) flat 0))
  **  (CharArray.missing_i g (((i + 1 ) * m ) + j ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_3 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (i <= 0)) (PreH3 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH4 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH6 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j < m)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : (0 <= left_override)) (PreH18 : (left_override <= 90)) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (i <= 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i + 1 ) * m ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth (((i + 1 ) * m ) + j ) flat 0))
  **  (CharArray.missing_i g (((i + 1 ) * m ) + j ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_4 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : (i > 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((j + 1 ) < m) ”
  &&  “ ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) + 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) + 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_5 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (i <= 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((j + 1 ) < m) ”
  &&  “ ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) + 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) + 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_6 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : (i <= 0)) (PreH4 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH5 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH7 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (1 <= m)) (PreH11 : (m <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= j)) (PreH15 : (j < m)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : (0 <= left_override)) (PreH19 : (left_override <= 90)) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((j + 1 ) < m) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (i <= 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) + 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) + 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_7 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : ((j + 1 ) < m)) (PreH2 : ((i + 1 ) >= n)) (PreH3 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH6 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH8 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (0 <= left_override)) (PreH20 : (left_override <= 90)) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((j + 1 ) < m) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) + 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) + 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_8 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((j + 1 ) >= m) ”
  &&  “ ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_9 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH5 : ((i + 1 ) < n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((j + 1 ) >= m) ”
  &&  “ ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_10 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : (i <= 0)) (PreH6 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH7 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH9 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (1 <= m)) (PreH13 : (m <= 100)) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : (0 <= j)) (PreH17 : (j < m)) (PreH18 : (65 <= c)) (PreH19 : (c <= 90)) (PreH20 : (0 <= left_override)) (PreH21 : (left_override <= 90)) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((j + 1 ) >= m) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (i <= 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_11 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((j + 1 ) >= m)) (PreH4 : ((i + 1 ) >= n)) (PreH5 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : (i > 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((j + 1 ) >= m) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_12 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH7 : (i > 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_13 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((i + 1 ) >= n)) (PreH6 : (i <= 0)) (PreH7 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH8 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH10 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (1 <= m)) (PreH14 : (m <= 100)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= j)) (PreH18 : (j < m)) (PreH19 : (65 <= c)) (PreH20 : (c <= 90)) (PreH21 : (0 <= left_override)) (PreH22 : (left_override <= 90)) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((i + 1 ) >= n) ”
  &&  “ (i <= 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_14 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : (i <= 0)) (PreH8 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH9 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH11 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (1 <= m)) (PreH15 : (m <= 100)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j < m)) (PreH20 : (65 <= c)) (PreH21 : (c <= 90)) (PreH22 : (0 <= left_override)) (PreH23 : (left_override <= 90)) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition conflicts_partial_solve_wit_15 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (left_override: Z)  (PreH1 : (left_override = 0)) (PreH2 : (j > 0)) (PreH3 : ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c)) (PreH4 : ((j + 1 ) < m)) (PreH5 : ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c)) (PreH6 : ((i + 1 ) < n)) (PreH7 : ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c)) (PreH8 : (i > 0)) (PreH9 : ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))) (PreH10 : (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m ))))) (PreH11 : (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m ))))) (PreH12 : ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (1 <= m)) (PreH16 : (m <= 100)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j < m)) (PreH21 : (65 <= c)) (PreH22 : (c <= 90)) (PreH23 : (0 <= left_override)) (PreH24 : (left_override <= 90)) (PreH25 : (((@Zlength Z) (flat)) = (n * m ))) (PreH26 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (left_override = 0) ”
  &&  “ (j > 0) ”
  &&  “ ((Znth (((i * m ) + j ) + 1 ) flat 0) <> c) ”
  &&  “ ((j + 1 ) < m) ”
  &&  “ ((Znth (((i + 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + j ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ ((i > 0) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((i + 1 ) < n) -> ((0 <= (((i + 1 ) * m ) + j )) /\ ((((i + 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= (((i * m ) + j ) + 1 )) /\ ((((i * m ) + j ) + 1 ) < (n * m )))) ”
  &&  “ ((j > 0) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (((g + ((((i * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((i * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((i * m ) + j ) - 1 ) 0 (n * m ) flat )
.

(*----- Function cell_colour -----*)

Definition cell_colour_safety_wit_1 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= left_override)) (PreH10 : (left_override <= 90)) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (CanonicalGrid flat )),
  ((( &( "c" ) )) # Char  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition cell_colour_safety_wit_2 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= left_override)) (PreH10 : (left_override <= 90)) (PreH11 : (65 <= c)) (PreH12 : (c <= 91)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )) (PreH15 : (NoConflictBelow flat n m i j left_override c )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition cell_colour_safety_wit_3 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (NeighborConflict flat n m i j c left_override )) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ False ”
.

Definition cell_colour_safety_wit_4 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((NeighborConflict flat n m i j c left_override ))) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ False ”
.

Definition cell_colour_safety_wit_5 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z)  (PreH1 : (c > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= left_override)) (PreH11 : (left_override <= 90)) (PreH12 : (65 <= c)) (PreH13 : (c <= 91)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )) (PreH16 : (NoConflictBelow flat n m i j left_override c )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition cell_colour_safety_wit_6 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (NeighborConflict flat n m i j c left_override )) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition cell_colour_safety_wit_7 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (NeighborConflict flat n m i j c left_override )) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "left_override" ) )) # Char  |-> left_override)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cell_colour_entail_wit_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= left_override)) (PreH10 : (left_override <= 90)) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (65 <= 65) ”
  &&  “ (65 <= 91) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (NoConflictBelow flat n m i j left_override 65 ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= left_override)) (PreH10 : (left_override <= 90)) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (NoConflictBelow flat n m i j left_override 65 ) ”
  &&  emp
).

Definition cell_colour_entail_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (0 <= left_override)) (PreH10 : (left_override <= 90)) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (CanonicalGrid flat )),
  (NoConflictBelow flat n m i j left_override 65 )
.

Definition cell_colour_entail_wit_2 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (NeighborConflict flat n m i j c left_override )) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (65 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 91) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (NoConflictBelow flat n m i j left_override (c + 1 ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (NeighborConflict flat n m i j c left_override )) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  TT && emp 
|--
  “ (NoConflictBelow flat n m i j left_override (c + 1 ) ) ”
  &&  emp
).

Definition cell_colour_entail_wit_2_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (NeighborConflict flat n m i j c left_override )) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (NoConflictBelow flat n m i j left_override (c + 1 ) )
.

Definition cell_colour_return_wit_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z)  (PreH1 : (c > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= left_override)) (PreH11 : (left_override <= 90)) (PreH12 : (65 <= c)) (PreH13 : (c <= 91)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )) (PreH16 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
|--
  “ (LeastLegalColor flat n m i j left_override 90 ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z)  (PreH1 : (c > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= left_override)) (PreH11 : (left_override <= 90)) (PreH12 : (65 <= c)) (PreH13 : (c <= 91)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )) (PreH16 : (NoConflictBelow flat n m i j left_override c )),
  TT && emp 
|--
  “ (LeastLegalColor flat n m i j left_override 90 ) ”
  &&  emp
).

Definition cell_colour_return_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z)  (PreH1 : (c > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= left_override)) (PreH11 : (left_override <= 90)) (PreH12 : (65 <= c)) (PreH13 : (c <= 91)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )) (PreH16 : (NoConflictBelow flat n m i j left_override c )),
  (LeastLegalColor flat n m i j left_override 90 )
.

Definition cell_colour_return_wit_2 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((NeighborConflict flat n m i j c left_override ))) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
|--
  “ (LeastLegalColor flat n m i j left_override c ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((NeighborConflict flat n m i j c left_override ))) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  TT && emp 
|--
  “ (LeastLegalColor flat n m i j left_override c ) ”
  &&  emp
).

Definition cell_colour_return_wit_2_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((NeighborConflict flat n m i j c left_override ))) (PreH4 : (CanonicalGrid flat )) (PreH5 : (c <= 90)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (0 <= left_override)) (PreH15 : (left_override <= 90)) (PreH16 : (65 <= c)) (PreH17 : (c <= 91)) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (NoConflictBelow flat n m i j left_override c )),
  (LeastLegalColor flat n m i j left_override c )
.

Definition cell_colour_partial_solve_wit_1 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (left_override: Z) (c: Z)  (PreH1 : (c <= 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (0 <= left_override)) (PreH11 : (left_override <= 90)) (PreH12 : (65 <= c)) (PreH13 : (c <= 91)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )) (PreH16 : (NoConflictBelow flat n m i j left_override c )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (0 <= left_override) ”
  &&  “ (left_override <= 90) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 91) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (NoConflictBelow flat n m i j left_override c ) ”
  &&  (CharArray.full g (n * m ) flat )
.

(*----- Function can_place -----*)

Definition can_place_safety_wit_1 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (1 <= s)) (PreH10 : (s <= 101)) (PreH11 : (65 <= c)) (PreH12 : (c <= 90)) (PreH13 : (((@Zlength Z) (flat)) = (n * m ))) (PreH14 : (CanonicalGrid flat )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + s )) ”
.

Definition can_place_safety_wit_2 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((i + s ) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((j + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + s )) ”
.

Definition can_place_safety_wit_3 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((i + s ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_4 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((j + s ) > m)) (PreH2 : ((i + s ) <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (((@Zlength Z) (flat)) = (n * m ))) (PreH16 : (CanonicalGrid flat )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_5 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (1 <= s)) (PreH10 : (s <= 101)) (PreH11 : (65 <= c)) (PreH12 : (c <= 90)) (PreH13 : ((i + s ) <= n)) (PreH14 : ((j + s ) <= m)) (PreH15 : (i <= r)) (PreH16 : (r <= (i + s ))) (PreH17 : (((@Zlength Z) (flat)) = (n * m ))) (PreH18 : (CanonicalGrid flat )) (PreH19 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + s )) ”
.

Definition can_place_safety_wit_6 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (1 <= s)) (PreH10 : (s <= 101)) (PreH11 : (65 <= c)) (PreH12 : (c <= 90)) (PreH13 : ((i + s ) <= n)) (PreH14 : ((j + s ) <= m)) (PreH15 : (i <= r)) (PreH16 : (r < (i + s ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + s ))) (PreH19 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((j + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + s )) ”
.

Definition can_place_safety_wit_7 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((r * m ) + q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((r * m ) + q )) ”
.

Definition can_place_safety_wit_8 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((r * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r * m )) ”
.

Definition can_place_safety_wit_9 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) <> 0)),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_10 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition can_place_safety_wit_11 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_12 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) = 0)),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition can_place_safety_wit_13 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) = 0)),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_14 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (1 <= s)) (PreH10 : (s <= 101)) (PreH11 : (65 <= c)) (PreH12 : (c <= 90)) (PreH13 : ((i + s ) <= n)) (PreH14 : ((j + s ) <= m)) (PreH15 : (j <= q)) (PreH16 : (q <= (j + s ))) (PreH17 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH18 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )) (PreH21 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH22 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((j + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + s )) ”
.

Definition can_place_safety_wit_15 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (j <= q)) (PreH17 : (q <= (j + s ))) (PreH18 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH19 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_16 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (i > 0)) (PreH2 : (q < (j + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (j <= q)) (PreH18 : (q <= (j + s ))) (PreH19 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH20 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((i - 1 ) * m ) + q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i - 1 ) * m ) + q )) ”
.

Definition can_place_safety_wit_17 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (i > 0)) (PreH2 : (q < (j + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (j <= q)) (PreH18 : (q <= (j + s ))) (PreH19 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH20 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((i - 1 ) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - 1 ) * m )) ”
.

Definition can_place_safety_wit_18 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (i > 0)) (PreH2 : (q < (j + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (j <= q)) (PreH18 : (q <= (j + s ))) (PreH19 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH20 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition can_place_safety_wit_19 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (i > 0)) (PreH2 : (q < (j + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (j <= q)) (PreH18 : (q <= (j + s ))) (PreH19 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH20 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_20 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + q ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_21 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH2 : (i > 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((i + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + s )) ”
.

Definition can_place_safety_wit_22 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (i <= 0)) (PreH2 : (q < (j + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (j <= q)) (PreH18 : (q <= (j + s ))) (PreH19 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH20 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + s )) ”
.

Definition can_place_safety_wit_23 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((i + s ) * m ) + q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + s ) * m ) + q )) ”
.

Definition can_place_safety_wit_24 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((((i + s ) * m ) + q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((i + s ) * m ) + q )) ”
.

Definition can_place_safety_wit_25 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((i + s ) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + s ) * m )) ”
.

Definition can_place_safety_wit_26 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (((i + s ) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i + s ) * m )) ”
.

Definition can_place_safety_wit_27 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + s )) ”
.

Definition can_place_safety_wit_28 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((i + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + s )) ”
.

Definition can_place_safety_wit_29 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_30 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_31 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition can_place_safety_wit_32 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_33 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition can_place_safety_wit_34 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_35 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition can_place_safety_wit_36 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_37 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition can_place_safety_wit_38 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_39 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (1 <= s)) (PreH10 : (s <= 101)) (PreH11 : (65 <= c)) (PreH12 : (c <= 90)) (PreH13 : ((i + s ) <= n)) (PreH14 : ((j + s ) <= m)) (PreH15 : (i <= r)) (PreH16 : (r <= (i + s ))) (PreH17 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH18 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH19 : (((@Zlength Z) (flat)) = (n * m ))) (PreH20 : (CanonicalGrid flat )) (PreH21 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH22 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH23 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + s )) ”
.

Definition can_place_safety_wit_40 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r < (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH19 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH24 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_41 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (j > 0)) (PreH2 : (r < (i + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (i <= r)) (PreH18 : (r <= (i + s ))) (PreH19 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH20 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH25 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((r * m ) + j ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((r * m ) + j ) - 1 )) ”
.

Definition can_place_safety_wit_42 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (j > 0)) (PreH2 : (r < (i + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (i <= r)) (PreH18 : (r <= (i + s ))) (PreH19 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH20 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH25 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((r * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((r * m ) + j )) ”
.

Definition can_place_safety_wit_43 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (j > 0)) (PreH2 : (r < (i + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (i <= r)) (PreH18 : (r <= (i + s ))) (PreH19 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH20 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH25 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((r * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r * m )) ”
.

Definition can_place_safety_wit_44 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (j > 0)) (PreH2 : (r < (i + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (i <= r)) (PreH18 : (r <= (i + s ))) (PreH19 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH20 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH25 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_45 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) - 1 ) flat 0) = c)) (PreH2 : (j > 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_46 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH2 : (j > 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((j + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + s )) ”
.

Definition can_place_safety_wit_47 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (j <= 0)) (PreH2 : (r < (i + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (i <= r)) (PreH18 : (r <= (i + s ))) (PreH19 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH20 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH25 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((j + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + s )) ”
.

Definition can_place_safety_wit_48 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((((r * m ) + j ) + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((r * m ) + j ) + s )) ”
.

Definition can_place_safety_wit_49 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((((r * m ) + j ) + s ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((r * m ) + j ) + s )) ”
.

Definition can_place_safety_wit_50 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((r * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((r * m ) + j )) ”
.

Definition can_place_safety_wit_51 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (((r * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((r * m ) + j )) ”
.

Definition can_place_safety_wit_52 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((r * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r * m )) ”
.

Definition can_place_safety_wit_53 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r * m )) ”
.

Definition can_place_safety_wit_54 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_55 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition can_place_safety_wit_56 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition can_place_safety_wit_57 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_58 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition can_place_safety_wit_59 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_60 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition can_place_safety_wit_61 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_62 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition can_place_safety_wit_63 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_safety_wit_64 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH19 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH24 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition can_place_entail_wit_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((j + s ) <= m)) (PreH2 : ((i + s ) <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (((@Zlength Z) (flat)) = (n * m ))) (PreH16 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= i) ”
  &&  “ (i <= (i + s )) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s ((i - i ) * s ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((j + s ) <= m)) (PreH2 : ((i + s ) <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (((@Zlength Z) (flat)) = (n * m ))) (PreH16 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ (EmptySquarePrefix flat m i j s ((i - i ) * s ) ) ”
  &&  emp
).

Definition can_place_entail_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((j + s ) <= m)) (PreH2 : ((i + s ) <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (((@Zlength Z) (flat)) = (n * m ))) (PreH16 : (CanonicalGrid flat )),
  (EmptySquarePrefix flat m i j s ((i - i ) * s ) )
.

Definition can_place_entail_wit_2 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r < (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= r) ”
  &&  “ (r < (i + s )) ”
  &&  “ (j <= j) ”
  &&  “ (j <= (j + s )) ”
  &&  “ ((j < (j + s )) -> ((0 <= ((r * m ) + j )) /\ (((r * m ) + j ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (j - j ) ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r < (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  TT && emp 
|--
  “ (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (j - j ) ) ) ”
  &&  “ ((j < (j + s )) -> ((0 <= ((r * m ) + j )) /\ (((r * m ) + j ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_2_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r < (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (j - j ) ) )
.

Definition can_place_entail_wit_2_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r < (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  ((j < (j + s )) -> ((0 <= ((r * m ) + j )) /\ (((r * m ) + j ) < (n * m ))))
.

Definition can_place_entail_wit_3 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= (i + s )) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (((r + 1 ) - i ) * s ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  TT && emp 
|--
  “ (EmptySquarePrefix flat m i j s (((r + 1 ) - i ) * s ) ) ”
  &&  emp
).

Definition can_place_entail_wit_3_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  (EmptySquarePrefix flat m i j s (((r + 1 ) - i ) * s ) )
.

Definition can_place_entail_wit_4 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) = 0)),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= r) ”
  &&  “ (r < (i + s )) ”
  &&  “ (j <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (j + s )) ”
  &&  “ (((q + 1 ) < (j + s )) -> ((0 <= ((r * m ) + (q + 1 ) )) /\ (((r * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (((r - i ) * s ) + ((q + 1 ) - j ) ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) = 0)),
  TT && emp 
|--
  “ (EmptySquarePrefix flat m i j s (((r - i ) * s ) + ((q + 1 ) - j ) ) ) ”
  &&  “ (((q + 1 ) < (j + s )) -> ((0 <= ((r * m ) + (q + 1 ) )) /\ (((r * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_4_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) = 0)),
  (EmptySquarePrefix flat m i j s (((r - i ) * s ) + ((q + 1 ) - j ) ) )
.

Definition can_place_entail_wit_4_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) = 0)),
  (((q + 1 ) < (j + s )) -> ((0 <= ((r * m ) + (q + 1 ) )) /\ (((r * m ) + (q + 1 ) ) < (n * m ))))
.

Definition can_place_entail_wit_5 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= j) ”
  &&  “ (j <= (j + s )) ”
  &&  “ (((j < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + j )) /\ ((((i + s ) * m ) + j ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c (j - j ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  TT && emp 
|--
  “ (HorizontalBoundaryClearPrefix flat n m i j s c (j - j ) ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (((j < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + j )) /\ ((((i + s ) * m ) + j ) < (n * m )))) ”
  &&  “ (((j < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_5_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  (HorizontalBoundaryClearPrefix flat n m i j s c (j - j ) )
.

Definition can_place_entail_wit_5_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  (EmptySquarePrefix flat m i j s (s * s ) )
.

Definition can_place_entail_wit_5_split_goal_3 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  (((j < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + j )) /\ ((((i + s ) * m ) + j ) < (n * m ))))
.

Definition can_place_entail_wit_5_split_goal_4 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((@Zlength Z) (flat)) = (n * m ))) (PreH19 : (CanonicalGrid flat )) (PreH20 : (EmptySquarePrefix flat m i j s ((r - i ) * s ) )),
  (((j < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + j )) /\ ((((i - 1 ) * m ) + j ) < (n * m ))))
.

Definition can_place_entail_wit_6_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (j + s )) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_6_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) )
.

Definition can_place_entail_wit_6_1_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m ))))
.

Definition can_place_entail_wit_6_2 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (j + s )) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  emp
).

Definition can_place_entail_wit_6_2_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) >= n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) )
.

Definition can_place_entail_wit_6_3 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (j + s )) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_6_3_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) )
.

Definition can_place_entail_wit_6_3_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m ))))
.

Definition can_place_entail_wit_6_4 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (j + s )) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) ) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_6_4_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (HorizontalBoundaryClearPrefix flat n m i j s c ((q + 1 ) - j ) )
.

Definition can_place_entail_wit_6_4_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((((q + 1 ) < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + (q + 1 ) )) /\ ((((i + s ) * m ) + (q + 1 ) ) < (n * m ))))
.

Definition can_place_entail_wit_6_4_split_goal_3 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) <> c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ((((q + 1 ) < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + (q + 1 ) )) /\ ((((i - 1 ) * m ) + (q + 1 ) ) < (n * m ))))
.

Definition can_place_entail_wit_7 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (j <= q)) (PreH17 : (q <= (j + s ))) (PreH18 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH19 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= i) ”
  &&  “ (i <= (i + s )) ”
  &&  “ (((i < (i + s )) /\ (j > 0)) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (((i < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((i * m ) + j ) + s )) /\ ((((i * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c (i - i ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (j <= q)) (PreH17 : (q <= (j + s ))) (PreH18 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH19 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ (VerticalBoundaryClearPrefix flat n m i j s c (i - i ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (((i < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((i * m ) + j ) + s )) /\ ((((i * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((i < (i + s )) /\ (j > 0)) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_7_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (j <= q)) (PreH17 : (q <= (j + s ))) (PreH18 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH19 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (VerticalBoundaryClearPrefix flat n m i j s c (i - i ) )
.

Definition can_place_entail_wit_7_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (j <= q)) (PreH17 : (q <= (j + s ))) (PreH18 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH19 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (HorizontalBoundaryClearPrefix flat n m i j s c s )
.

Definition can_place_entail_wit_7_split_goal_3 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (j <= q)) (PreH17 : (q <= (j + s ))) (PreH18 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH19 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (((i < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((i * m ) + j ) + s )) /\ ((((i * m ) + j ) + s ) < (n * m ))))
.

Definition can_place_entail_wit_7_split_goal_4 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (q >= (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (j <= q)) (PreH17 : (q <= (j + s ))) (PreH18 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH19 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (((i < (i + s )) /\ (j > 0)) -> ((0 <= (((i * m ) + j ) - 1 )) /\ ((((i * m ) + j ) - 1 ) < (n * m ))))
.

Definition can_place_entail_wit_8_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= (i + s )) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_8_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) )
.

Definition can_place_entail_wit_8_1_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m ))))
.

Definition can_place_entail_wit_8_2 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= (i + s )) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  emp
).

Definition can_place_entail_wit_8_2_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) >= m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) )
.

Definition can_place_entail_wit_8_3 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= (i + s )) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_8_3_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) )
.

Definition can_place_entail_wit_8_3_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m ))))
.

Definition can_place_entail_wit_8_4 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= (i + s )) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) ) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m )))) ”
  &&  “ ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m )))) ”
  &&  emp
).

Definition can_place_entail_wit_8_4_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (VerticalBoundaryClearPrefix flat n m i j s c ((r + 1 ) - i ) )
.

Definition can_place_entail_wit_8_4_split_goal_2 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((((r + 1 ) < (i + s )) /\ ((j + s ) < m)) -> ((0 <= ((((r + 1 ) * m ) + j ) + s )) /\ (((((r + 1 ) * m ) + j ) + s ) < (n * m ))))
.

Definition can_place_entail_wit_8_4_split_goal_3 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) <> c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ((((r + 1 ) < (i + s )) /\ (j > 0)) -> ((0 <= ((((r + 1 ) * m ) + j ) - 1 )) /\ (((((r + 1 ) * m ) + j ) - 1 ) < (n * m ))))
.

Definition can_place_return_wit_1 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH19 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH24 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (1 = 1) ”
  &&  “ (CanPlace flat n m i j s c ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH19 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH24 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ (CanPlace flat n m i j s c ) ”
  &&  emp
).

Definition can_place_return_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (r >= (i + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r <= (i + s ))) (PreH18 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH19 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH20 : (((@Zlength Z) (flat)) = (n * m ))) (PreH21 : (CanonicalGrid flat )) (PreH22 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH23 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH24 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CanPlace flat n m i j s c )
.

Definition can_place_return_wit_2 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_2_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : (j <= 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_3 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_3_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) + s ) flat 0) = c)) (PreH2 : ((j + s ) < m)) (PreH3 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH4 : (j > 0)) (PreH5 : (r < (i + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (i <= r)) (PreH21 : (r <= (i + s ))) (PreH22 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH23 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH28 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_4 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) - 1 ) flat 0) = c)) (PreH2 : (j > 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) - 1 ) flat 0) = c)) (PreH2 : (j > 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_4_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((Znth (((r * m ) + j ) - 1 ) flat 0) = c)) (PreH2 : (j > 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_5 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_5_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : (i <= 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_6 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_6_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i + s ) * m ) + q ) flat 0) = c)) (PreH2 : ((i + s ) < n)) (PreH3 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH4 : (i > 0)) (PreH5 : (q < (j + s ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (1 <= s)) (PreH15 : (s <= 101)) (PreH16 : (65 <= c)) (PreH17 : (c <= 90)) (PreH18 : ((i + s ) <= n)) (PreH19 : ((j + s ) <= m)) (PreH20 : (j <= q)) (PreH21 : (q <= (j + s ))) (PreH22 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH23 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH24 : (((@Zlength Z) (flat)) = (n * m ))) (PreH25 : (CanonicalGrid flat )) (PreH26 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH27 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_7 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + q ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + q ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_7_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((Znth (((i - 1 ) * m ) + q ) flat 0) = c)) (PreH2 : (i > 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_8 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) <> 0)),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) <> 0)),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_8_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )) (PreH24 : ((Znth ((r * m ) + q ) flat 0) <> 0)),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_9 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((i + s ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((i + s ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_9_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((i + s ) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : (((@Zlength Z) (flat)) = (n * m ))) (PreH15 : (CanonicalGrid flat )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_return_wit_10 :=
(
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((j + s ) > m)) (PreH2 : ((i + s ) <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (((@Zlength Z) (flat)) = (n * m ))) (PreH16 : (CanonicalGrid flat )),
  (CharArray.full g (n * m ) flat )
|--
  “ (0 = 0) ”
  &&  “ ~((CanPlace flat n m i j s c )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((j + s ) > m)) (PreH2 : ((i + s ) <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (((@Zlength Z) (flat)) = (n * m ))) (PreH16 : (CanonicalGrid flat )),
  TT && emp 
|--
  “ ~((CanPlace flat n m i j s c )) ”
  &&  emp
).

Definition can_place_return_wit_10_split_goal_1 :=
forall (flat: (@list Z)) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z)  (PreH1 : ((j + s ) > m)) (PreH2 : ((i + s ) <= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : (((@Zlength Z) (flat)) = (n * m ))) (PreH16 : (CanonicalGrid flat )),
  ~((CanPlace flat n m i j s c ))
.

Definition can_place_partial_solve_wit_1 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z) (q: Z)  (PreH1 : (q < (j + s ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (1 <= s)) (PreH11 : (s <= 101)) (PreH12 : (65 <= c)) (PreH13 : (c <= 90)) (PreH14 : ((i + s ) <= n)) (PreH15 : ((j + s ) <= m)) (PreH16 : (i <= r)) (PreH17 : (r < (i + s ))) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (q < (j + s )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= r) ”
  &&  “ (r < (i + s )) ”
  &&  “ (j <= q) ”
  &&  “ (q <= (j + s )) ”
  &&  “ ((q < (j + s )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (((r - i ) * s ) + (q - j ) ) ) ”
  &&  (((g + (((r * m ) + q ) * sizeof(CHAR)))) # Char  |-> (Znth ((r * m ) + q ) flat 0))
  **  (CharArray.missing_i g ((r * m ) + q ) 0 (n * m ) flat )
.

Definition can_place_partial_solve_wit_2 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : (i > 0)) (PreH2 : (q < (j + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (j <= q)) (PreH18 : (q <= (j + s ))) (PreH19 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH20 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (i > 0) ”
  &&  “ (q < (j + s )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= q) ”
  &&  “ (q <= (j + s )) ”
  &&  “ (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m )))) ”
  &&  “ (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) ) ”
  &&  (((g + ((((i - 1 ) * m ) + q ) * sizeof(CHAR)))) # Char  |-> (Znth (((i - 1 ) * m ) + q ) flat 0))
  **  (CharArray.missing_i g (((i - 1 ) * m ) + q ) 0 (n * m ) flat )
.

Definition can_place_partial_solve_wit_3 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c)) (PreH3 : (i > 0)) (PreH4 : (q < (j + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (j <= q)) (PreH20 : (q <= (j + s ))) (PreH21 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH22 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((i + s ) < n) ”
  &&  “ ((Znth (((i - 1 ) * m ) + q ) flat 0) <> c) ”
  &&  “ (i > 0) ”
  &&  “ (q < (j + s )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= q) ”
  &&  “ (q <= (j + s )) ”
  &&  “ (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m )))) ”
  &&  “ (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) ) ”
  &&  (((g + ((((i + s ) * m ) + q ) * sizeof(CHAR)))) # Char  |-> (Znth (((i + s ) * m ) + q ) flat 0))
  **  (CharArray.missing_i g (((i + s ) * m ) + q ) 0 (n * m ) flat )
.

Definition can_place_partial_solve_wit_4 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (q: Z)  (PreH1 : ((i + s ) < n)) (PreH2 : (i <= 0)) (PreH3 : (q < (j + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (j <= q)) (PreH19 : (q <= (j + s ))) (PreH20 : (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m ))))) (PreH21 : (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((i + s ) < n) ”
  &&  “ (i <= 0) ”
  &&  “ (q < (j + s )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (j <= q) ”
  &&  “ (q <= (j + s )) ”
  &&  “ (((q < (j + s )) /\ (i > 0)) -> ((0 <= (((i - 1 ) * m ) + q )) /\ ((((i - 1 ) * m ) + q ) < (n * m )))) ”
  &&  “ (((q < (j + s )) /\ ((i + s ) < n)) -> ((0 <= (((i + s ) * m ) + q )) /\ ((((i + s ) * m ) + q ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c (q - j ) ) ”
  &&  (((g + ((((i + s ) * m ) + q ) * sizeof(CHAR)))) # Char  |-> (Znth (((i + s ) * m ) + q ) flat 0))
  **  (CharArray.missing_i g (((i + s ) * m ) + q ) 0 (n * m ) flat )
.

Definition can_place_partial_solve_wit_5 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : (j > 0)) (PreH2 : (r < (i + s ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j < m)) (PreH11 : (1 <= s)) (PreH12 : (s <= 101)) (PreH13 : (65 <= c)) (PreH14 : (c <= 90)) (PreH15 : ((i + s ) <= n)) (PreH16 : ((j + s ) <= m)) (PreH17 : (i <= r)) (PreH18 : (r <= (i + s ))) (PreH19 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH20 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH21 : (((@Zlength Z) (flat)) = (n * m ))) (PreH22 : (CanonicalGrid flat )) (PreH23 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH24 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH25 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (j > 0) ”
  &&  “ (r < (i + s )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= r) ”
  &&  “ (r <= (i + s )) ”
  &&  “ (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) ) ”
  &&  (((g + ((((r * m ) + j ) - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (((r * m ) + j ) - 1 ) flat 0))
  **  (CharArray.missing_i g (((r * m ) + j ) - 1 ) 0 (n * m ) flat )
.

Definition can_place_partial_solve_wit_6 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c)) (PreH3 : (j > 0)) (PreH4 : (r < (i + s ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (1 <= s)) (PreH14 : (s <= 101)) (PreH15 : (65 <= c)) (PreH16 : (c <= 90)) (PreH17 : ((i + s ) <= n)) (PreH18 : ((j + s ) <= m)) (PreH19 : (i <= r)) (PreH20 : (r <= (i + s ))) (PreH21 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH22 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH23 : (((@Zlength Z) (flat)) = (n * m ))) (PreH24 : (CanonicalGrid flat )) (PreH25 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH26 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH27 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((j + s ) < m) ”
  &&  “ ((Znth (((r * m ) + j ) - 1 ) flat 0) <> c) ”
  &&  “ (j > 0) ”
  &&  “ (r < (i + s )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= r) ”
  &&  “ (r <= (i + s )) ”
  &&  “ (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) ) ”
  &&  (((g + ((((r * m ) + j ) + s ) * sizeof(CHAR)))) # Char  |-> (Znth (((r * m ) + j ) + s ) flat 0))
  **  (CharArray.missing_i g (((r * m ) + j ) + s ) 0 (n * m ) flat )
.

Definition can_place_partial_solve_wit_7 :=
forall (flat: (@list Z)) (g: Z) (n: Z) (m: Z) (i: Z) (j: Z) (s: Z) (c: Z) (r: Z)  (PreH1 : ((j + s ) < m)) (PreH2 : (j <= 0)) (PreH3 : (r < (i + s ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= m)) (PreH7 : (m <= 100)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j < m)) (PreH12 : (1 <= s)) (PreH13 : (s <= 101)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : ((i + s ) <= n)) (PreH17 : ((j + s ) <= m)) (PreH18 : (i <= r)) (PreH19 : (r <= (i + s ))) (PreH20 : (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m ))))) (PreH21 : (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m ))))) (PreH22 : (((@Zlength Z) (flat)) = (n * m ))) (PreH23 : (CanonicalGrid flat )) (PreH24 : (EmptySquarePrefix flat m i j s (s * s ) )) (PreH25 : (HorizontalBoundaryClearPrefix flat n m i j s c s )) (PreH26 : (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ ((j + s ) < m) ”
  &&  “ (j <= 0) ”
  &&  “ (r < (i + s )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= s) ”
  &&  “ (s <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ ((i + s ) <= n) ”
  &&  “ ((j + s ) <= m) ”
  &&  “ (i <= r) ”
  &&  “ (r <= (i + s )) ”
  &&  “ (((r < (i + s )) /\ (j > 0)) -> ((0 <= (((r * m ) + j ) - 1 )) /\ ((((r * m ) + j ) - 1 ) < (n * m )))) ”
  &&  “ (((r < (i + s )) /\ ((j + s ) < m)) -> ((0 <= (((r * m ) + j ) + s )) /\ ((((r * m ) + j ) + s ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  “ (EmptySquarePrefix flat m i j s (s * s ) ) ”
  &&  “ (HorizontalBoundaryClearPrefix flat n m i j s c s ) ”
  &&  “ (VerticalBoundaryClearPrefix flat n m i j s c (r - i ) ) ”
  &&  (((g + ((((r * m ) + j ) + s ) * sizeof(CHAR)))) # Char  |-> (Znth (((r * m ) + j ) + s ) flat 0))
  **  (CharArray.missing_i g (((r * m ) + j ) + s ) 0 (n * m ) flat )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (n: Z) (m: Z) (g: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (CharArray.full_shape g (n * m ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (CharArray.full g (n * m ) ((@replace_Znth Z) (((i * m ) + j )) (0) (flat)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (CharArray.full g (n * m ) ((@replace_Znth Z) (((i * m ) + j )) (0) (flat)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) flat )
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (CharArray.full g (n * m ) flat )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (grid: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (grid)) = (n * m ))) (PreH9 : (CanonicalGrid grid )) (PreH10 : (GreedyPlacementTrace n m (i * m ) grid )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) grid )
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH14 : ((Znth ((i * m ) + j ) grid 0) = 0)),
  ((( &( "c" ) )) # Char  |->_)
  **  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH14 : ((Znth ((i * m ) + j ) grid 0) = 0)),
  ((( &( "t" ) )) # Char  |->_)
  **  ((( &( "c" ) )) # Char  |-> 0)
  **  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (65 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 65) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (c = 0)) (PreH12 : (((@Zlength Z) (grid)) = (n * m ))) (PreH13 : (CanonicalGrid grid )) (PreH14 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH15 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH16 : (NoPlaceableColorBelow grid n m i j t )) (PreH17 : (65 <= available)) (PreH18 : (available <= 69)) (PreH19 : (CanPlace grid n m i j 1 available )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "t" ) )) # Char  |-> t)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (90 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 90) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (t <= 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= t)) (PreH11 : (t <= 91)) (PreH12 : (c = 0)) (PreH13 : (((@Zlength Z) (grid)) = (n * m ))) (PreH14 : (CanonicalGrid grid )) (PreH15 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH16 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH17 : (NoPlaceableColorBelow grid n m i j t )) (PreH18 : (65 <= available)) (PreH19 : (available <= 69)) (PreH20 : (CanPlace grid n m i j 1 available )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "t" ) )) # Char  |-> t)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (CanPlace grid n m i j 1 t )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval = 0)),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "t" ) )) # Char  |-> t)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ False ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanPlace grid n m i j 1 t ))) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval <> 0)),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "t" ) )) # Char  |-> t)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ False ”
.

Definition solver_safety_wit_20 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (t > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= t)) (PreH11 : (t <= 91)) (PreH12 : (c = 0)) (PreH13 : (((@Zlength Z) (grid)) = (n * m ))) (PreH14 : (CanonicalGrid grid )) (PreH15 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH16 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH17 : (NoPlaceableColorBelow grid n m i j t )) (PreH18 : (65 <= available)) (PreH19 : (available <= 69)) (PreH20 : (CanPlace grid n m i j 1 available )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) grid )
|--
  “ False ”
) \/
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (t > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= t)) (PreH11 : (t <= 91)) (PreH12 : (c = 0)) (PreH13 : (((@Zlength Z) (grid)) = (n * m ))) (PreH14 : (CanonicalGrid grid )) (PreH15 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH16 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH17 : (NoPlaceableColorBelow grid n m i j t )) (PreH18 : (65 <= available)) (PreH19 : (available <= 69)) (PreH20 : (CanPlace grid n m i j 1 available )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) grid )
|--
  “ False ”
).

Definition solver_safety_wit_20_split_goal_1 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (t > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= t)) (PreH11 : (t <= 91)) (PreH12 : (c = 0)) (PreH13 : (((@Zlength Z) (grid)) = (n * m ))) (PreH14 : (CanonicalGrid grid )) (PreH15 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH16 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH17 : (NoPlaceableColorBelow grid n m i j t )) (PreH18 : (65 <= available)) (PreH19 : (available <= 69)) (PreH20 : (CanPlace grid n m i j 1 available )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) grid )
|--
  “ False ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanPlace grid n m i j 1 t ))) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval = 0)),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "t" ) )) # Char  |-> t)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanPlace grid n m i j 1 t ))) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval = 0)),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "t" ) )) # Char  |-> t)
  **  ((( &( "c" ) )) # Char  |-> c)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  ((( &( "size" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (1 <= size)) (PreH12 : (size <= (n - i ))) (PreH13 : (size <= (m - j ))) (PreH14 : (((@Zlength Z) (grid)) = (n * m ))) (PreH15 : (CanonicalGrid grid )) (PreH16 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH17 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH18 : (LeastLegalColor grid n m i j 0 c )) (PreH19 : (GreedySideState grid n m i j c size )) (PreH20 : (ChosenSquareState grid n m i j c size )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (CharArray.full g (n * m ) grid )
|--
  “ ((j + size ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + size )) ”
.

Definition solver_safety_wit_25_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : ((j + size ) < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (((@Zlength Z) (grid)) = (n * m ))) (PreH16 : (CanonicalGrid grid )) (PreH17 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH18 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH19 : (LeastLegalColor grid n m i j 0 c )) (PreH20 : (GreedySideState grid n m i j c size )) (PreH21 : (ChosenSquareState grid n m i j c size )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (CharArray.full g (n * m ) grid )
|--
  “ ((size + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition solver_safety_wit_26_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : ((j + size ) < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (((@Zlength Z) (grid)) = (n * m ))) (PreH16 : (CanonicalGrid grid )) (PreH17 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH18 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH19 : (LeastLegalColor grid n m i j 0 c )) (PreH20 : (GreedySideState grid n m i j c size )) (PreH21 : (ChosenSquareState grid n m i j c size )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (CanPlace grid n m i j (size + 1 ) c )) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
|--
  “ False ”
.

Definition solver_safety_wit_28_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((CanPlace grid n m i j (size + 1 ) c ))) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
|--
  “ False ”
.

Definition solver_safety_wit_29_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (CanPlace grid n m i j (size + 1 ) c )) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
|--
  “ ((j + size ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + size )) ”
.

Definition solver_safety_wit_30_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
|--
  “ ((size + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition solver_safety_wit_31_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (1 <= size)) (PreH12 : (size <= (n - i ))) (PreH13 : (size <= (m - j ))) (PreH14 : (i <= r)) (PreH15 : (r <= (i + size ))) (PreH16 : (((@Zlength Z) (before)) = (n * m ))) (PreH17 : (((@Zlength Z) (current)) = (n * m ))) (PreH18 : (CanonicalGrid before )) (PreH19 : (CanonicalGrid current )) (PreH20 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH21 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH22 : (SettledSquareState before n m i j c size )) (PreH23 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) current )
|--
  “ ((i + size ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + size )) ”
.

Definition solver_safety_wit_33_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (1 <= size)) (PreH12 : (size <= (n - i ))) (PreH13 : (size <= (m - j ))) (PreH14 : (i <= r)) (PreH15 : (r < (i + size ))) (PreH16 : (j <= q)) (PreH17 : (q <= (j + size ))) (PreH18 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH19 : (((@Zlength Z) (before)) = (n * m ))) (PreH20 : (((@Zlength Z) (current)) = (n * m ))) (PreH21 : (CanonicalGrid before )) (PreH22 : (CanonicalGrid current )) (PreH23 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH24 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH25 : (SettledSquareState before n m i j c size )) (PreH26 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) current )
|--
  “ ((j + size ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + size )) ”
.

Definition solver_safety_wit_34_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q >= (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) current )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition solver_safety_wit_35_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q >= (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (CharArray.full g (n * m ) current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q < (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  (CharArray.full g (n * m ) ((@replace_Znth Z) (((r * m ) + q )) (c) (current)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition solver_safety_wit_37_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q < (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  (CharArray.full g (n * m ) ((@replace_Znth Z) (((r * m ) + q )) (c) (current)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q < (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) current )
|--
  “ (((r * m ) + q ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((r * m ) + q )) ”
.

Definition solver_safety_wit_39_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q < (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  (CharArray.full g (n * m ) current )
|--
  “ ((r * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r * m )) ”
.

Definition solver_safety_wit_40 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full g (n * m ) grid )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r >= (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) current )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_43_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r >= (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (((@Zlength Z) (grid)) = (n * m ))) (PreH10 : (CanonicalGrid grid )) (PreH11 : (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) grid )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (((@Zlength Z) (grid)) = (n * m ))) (PreH10 : (CanonicalGrid grid )) (PreH11 : (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (m: Z) (g: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)),
  (CharArray.full_shape g (n * m ) )
|--
  EX (flat: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (ZeroPrefix flat (0 * m ) ) ”
  &&  (CharArray.full g (n * m ) flat )
) \/
(
forall (n: Z) (m: Z) (g: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)),
  (CharArray.full_shape g (n * m ) )
|--
  EX (flat: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (ZeroPrefix flat (0 * m ) ) ”
  &&  (CharArray.full g (n * m ) flat )
).

Definition solver_entail_wit_2 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  (CharArray.full g (n * m ) flat )
|--
  EX (flat_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ ((0 < m) -> ((0 <= ((i * m ) + 0 )) /\ (((i * m ) + 0 ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat_2)) = (n * m )) ”
  &&  “ (ZeroPrefix flat_2 ((i * m ) + 0 ) ) ”
  &&  (CharArray.full g (n * m ) flat_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  TT && emp 
|--
  “ (ZeroPrefix flat ((i * m ) + 0 ) ) ”
  &&  “ ((0 < m) -> ((0 <= ((i * m ) + 0 )) /\ (((i * m ) + 0 ) < (n * m )))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  (ZeroPrefix flat ((i * m ) + 0 ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  ((0 < m) -> ((0 <= ((i * m ) + 0 )) /\ (((i * m ) + 0 ) < (n * m ))))
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (CharArray.full g (n * m ) flat )
|--
  EX (flat_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (flat_2)) = (n * m )) ”
  &&  “ (ZeroPrefix flat_2 ((i + 1 ) * m ) ) ”
  &&  (CharArray.full g (n * m ) flat_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  TT && emp 
|--
  “ (ZeroPrefix flat ((i + 1 ) * m ) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (ZeroPrefix flat ((i + 1 ) * m ) )
.

Definition solver_entail_wit_4 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (CharArray.full g (n * m ) ((@replace_Znth Z) (((i * m ) + j )) (0) (flat)) )
|--
  EX (flat_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat_2)) = (n * m )) ”
  &&  “ (ZeroPrefix flat_2 ((i * m ) + (j + 1 ) ) ) ”
  &&  (CharArray.full g (n * m ) flat_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  TT && emp 
|--
  “ (ZeroPrefix ((@replace_Znth Z) (((i * m ) + j )) (0) (flat)) ((i * m ) + (j + 1 ) ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((i * m ) + j )) (0) (flat)))) = (n * m )) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m )))) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (ZeroPrefix ((@replace_Znth Z) (((i * m ) + j )) (0) (flat)) ((i * m ) + (j + 1 ) ) )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (((@Zlength Z) (((@replace_Znth Z) (((i * m ) + j )) (0) (flat)))) = (n * m ))
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m ))))
.

Definition solver_entail_wit_5 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  (CharArray.full g (n * m ) flat )
|--
  EX (grid: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (GreedyPlacementTrace n m (0 * m ) grid ) ”
  &&  (CharArray.full g (n * m ) grid )
) \/
(
forall (n: Z) (m: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  TT && emp 
|--
  “ (GreedyPlacementTrace n m (0 * m ) flat ) ”
  &&  “ (CanonicalGrid flat ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  (GreedyPlacementTrace n m (0 * m ) flat )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (flat: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (flat)) = (n * m ))) (PreH9 : (ZeroPrefix flat (i * m ) )),
  (CanonicalGrid flat )
.

Definition solver_entail_wit_6 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (grid: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (grid)) = (n * m ))) (PreH9 : (CanonicalGrid grid )) (PreH10 : (GreedyPlacementTrace n m (i * m ) grid )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ ((0 < m) -> ((0 <= ((i * m ) + 0 )) /\ (((i * m ) + 0 ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + 0 ) grid_2 ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (grid: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (grid)) = (n * m ))) (PreH9 : (CanonicalGrid grid )) (PreH10 : (GreedyPlacementTrace n m (i * m ) grid )),
  TT && emp 
|--
  “ (GreedyPlacementTrace n m ((i * m ) + 0 ) grid ) ”
  &&  “ ((0 < m) -> ((0 <= ((i * m ) + 0 )) /\ (((i * m ) + 0 ) < (n * m )))) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (grid: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (grid)) = (n * m ))) (PreH9 : (CanonicalGrid grid )) (PreH10 : (GreedyPlacementTrace n m (i * m ) grid )),
  (GreedyPlacementTrace n m ((i * m ) + 0 ) grid )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (grid: (@list Z))  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (grid)) = (n * m ))) (PreH9 : (CanonicalGrid grid )) (PreH10 : (GreedyPlacementTrace n m (i * m ) grid )),
  ((0 < m) -> ((0 <= ((i * m ) + 0 )) /\ (((i * m ) + 0 ) < (n * m ))))
.

Definition solver_entail_wit_7 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH14 : ((Znth ((i * m ) + j ) grid 0) <> 0)),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid_2 ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH14 : ((Znth ((i * m ) + j ) grid 0) <> 0)),
  TT && emp 
|--
  “ (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid ) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH14 : ((Znth ((i * m ) + j ) grid 0) <> 0)),
  (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid )
.

Definition solver_entail_wit_8 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH14 : ((Znth ((i * m ) + j ) grid 0) = 0)),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z))  (available: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= 65) ”
  &&  “ (65 <= 91) ”
  &&  “ (0 = 0) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (NoPlaceableColorBelow grid_2 n m i j 65 ) ”
  &&  “ (65 <= available) ”
  &&  “ (available <= 69) ”
  &&  “ (CanPlace grid_2 n m i j 1 available ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH14 : ((Znth ((i * m ) + j ) grid 0) = 0)),
  TT && emp 
|--
  EX (available: Z) ,
  “ (65 <= 65) ”
  &&  “ (65 <= 91) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (NoPlaceableColorBelow grid n m i j 65 ) ”
  &&  “ (65 <= available) ”
  &&  “ (available <= 69) ”
  &&  “ (CanPlace grid n m i j 1 available ) ”
  &&  emp
).

Definition solver_entail_wit_9_1 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (CanPlace grid n m i j 1 t )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval = 0)),
  (CharArray.full g (n * m ) grid )
|--
  “ (retval = 0) ”
  &&  “ ~((CanPlace grid n m i j 1 t )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (t <= 90) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 91) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (NoPlaceableColorBelow grid n m i j t ) ”
  &&  “ (65 <= available) ”
  &&  “ (available <= 69) ”
  &&  “ (CanPlace grid n m i j 1 available ) ”
  &&  “ (retval = 0) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_9_2 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanPlace grid n m i j 1 t ))) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval = 0)),
  (CharArray.full g (n * m ) grid )
|--
  “ (retval = 0) ”
  &&  “ ~((CanPlace grid n m i j 1 t )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (t <= 90) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 91) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (NoPlaceableColorBelow grid n m i j t ) ”
  &&  “ (65 <= available) ”
  &&  “ (available <= 69) ”
  &&  “ (CanPlace grid n m i j 1 available ) ”
  &&  “ (retval = 0) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_10_1 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (CanPlace grid n m i j 1 t )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval <> 0)),
  (CharArray.full g (n * m ) grid )
|--
  “ (retval = 1) ”
  &&  “ (CanPlace grid n m i j 1 t ) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (t <= 90) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 91) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (NoPlaceableColorBelow grid n m i j t ) ”
  &&  “ (65 <= available) ”
  &&  “ (available <= 69) ”
  &&  “ (CanPlace grid n m i j 1 available ) ”
  &&  “ (retval <> 0) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_10_2 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanPlace grid n m i j 1 t ))) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval <> 0)),
  (CharArray.full g (n * m ) grid )
|--
  “ (retval = 1) ”
  &&  “ (CanPlace grid n m i j 1 t ) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (t <= 90) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 91) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (NoPlaceableColorBelow grid n m i j t ) ”
  &&  “ (65 <= available) ”
  &&  “ (available <= 69) ”
  &&  “ (CanPlace grid n m i j 1 available ) ”
  &&  “ (retval <> 0) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_11 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (CanPlace grid n m i j 1 t )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval <> 0)),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 91) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (NoPlaceableColorBelow grid_2 n m i j t ) ”
  &&  “ (CanPlace grid_2 n m i j 1 t ) ”
  &&  “ (LeastLegalColor grid_2 n m i j 0 t ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (CanPlace grid n m i j 1 t )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval <> 0)),
  TT && emp 
|--
  “ (LeastLegalColor grid n m i j 0 t ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (CanPlace grid n m i j 1 t )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval <> 0)),
  (LeastLegalColor grid n m i j 0 t )
.

Definition solver_entail_wit_12_1 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (t > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= t)) (PreH11 : (t <= 91)) (PreH12 : (c = 0)) (PreH13 : (((@Zlength Z) (grid)) = (n * m ))) (PreH14 : (CanonicalGrid grid )) (PreH15 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH16 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH17 : (NoPlaceableColorBelow grid n m i j t )) (PreH18 : (65 <= available)) (PreH19 : (available <= 69)) (PreH20 : (CanPlace grid n m i j 1 available )),
  (CharArray.full g (n * m ) grid )
|--
  EX (t_2: Z)  (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t_2) ”
  &&  “ (t_2 <= 91) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (NoPlaceableColorBelow grid_2 n m i j c ) ”
  &&  “ (CanPlace grid_2 n m i j 1 c ) ”
  &&  “ (LeastLegalColor grid_2 n m i j 0 c ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (t > 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= t)) (PreH11 : (t <= 91)) (PreH12 : (c = 0)) (PreH13 : (((@Zlength Z) (grid)) = (n * m ))) (PreH14 : (CanonicalGrid grid )) (PreH15 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH16 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH17 : (NoPlaceableColorBelow grid n m i j t )) (PreH18 : (65 <= available)) (PreH19 : (available <= 69)) (PreH20 : (CanPlace grid n m i j 1 available )),
  TT && emp 
|--
  EX (t_2: Z) ,
  “ (65 <= t_2) ”
  &&  “ (t_2 <= 91) ”
  &&  “ (NoPlaceableColorBelow grid n m i j 0 ) ”
  &&  “ (CanPlace grid n m i j 1 0 ) ”
  &&  “ (LeastLegalColor grid n m i j 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_12_2_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 91) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (NoPlaceableColorBelow grid n m i j c ) ”
  &&  “ (CanPlace grid n m i j 1 c ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_13 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanPlace grid n m i j 1 t ))) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval = 0)),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z))  (available_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= 91) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (NoPlaceableColorBelow grid_2 n m i j (t + 1 ) ) ”
  &&  “ (65 <= available_2) ”
  &&  “ (available_2 <= 69) ”
  &&  “ (CanPlace grid_2 n m i j 1 available_2 ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((CanPlace grid n m i j 1 t ))) (PreH3 : (CanonicalGrid grid )) (PreH4 : (t <= 90)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j < m)) (PreH13 : (65 <= t)) (PreH14 : (t <= 91)) (PreH15 : (c = 0)) (PreH16 : (((@Zlength Z) (grid)) = (n * m ))) (PreH17 : (CanonicalGrid grid )) (PreH18 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH19 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH20 : (NoPlaceableColorBelow grid n m i j t )) (PreH21 : (65 <= available)) (PreH22 : (available <= 69)) (PreH23 : (CanPlace grid n m i j 1 available )) (PreH24 : (retval = 0)),
  TT && emp 
|--
  EX (available_2: Z) ,
  “ (65 <= (t + 1 )) ”
  &&  “ ((t + 1 ) <= 91) ”
  &&  “ (NoPlaceableColorBelow grid n m i j (t + 1 ) ) ”
  &&  “ (65 <= available_2) ”
  &&  “ (available_2 <= 69) ”
  &&  “ (CanPlace grid n m i j 1 available_2 ) ”
  &&  emp
).

Definition solver_entail_wit_14_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n - i )) ”
  &&  “ (1 <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (LeastLegalColor grid_2 n m i j 0 c ) ”
  &&  “ (GreedySideState grid_2 n m i j c 1 ) ”
  &&  “ (ChosenSquareState grid_2 n m i j c 1 ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  TT && emp 
|--
  “ (ChosenSquareState grid n m i j c 1 ) ”
  &&  “ (GreedySideState grid n m i j c 1 ) ”
  &&  “ (c <= 90) ”
  &&  “ (65 <= c) ”
  &&  emp
).

Definition solver_entail_wit_14_colour_found_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  (ChosenSquareState grid n m i j c 1 )
.

Definition solver_entail_wit_14_colour_found_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  (GreedySideState grid n m i j c 1 )
.

Definition solver_entail_wit_14_colour_found_split_goal_3 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  (c <= 90)
.

Definition solver_entail_wit_14_colour_found_split_goal_4 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (t: Z) (grid: (@list Z)) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= t)) (PreH10 : (t <= 91)) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH14 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH15 : (NoPlaceableColorBelow grid n m i j c )) (PreH16 : (CanPlace grid n m i j 1 c )) (PreH17 : (LeastLegalColor grid n m i j 0 c )),
  (65 <= c)
.

Definition solver_entail_wit_15_1_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : ((j + size ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (((@Zlength Z) (grid)) = (n * m ))) (PreH16 : (CanonicalGrid grid )) (PreH17 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH18 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH19 : (LeastLegalColor grid n m i j 0 c )) (PreH20 : (GreedySideState grid n m i j c size )) (PreH21 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  “ ((j + size ) >= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_15_2_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((CanPlace grid n m i j (size + 1 ) c ))) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  “ (retval = 0) ”
  &&  “ (retval = 0) ”
  &&  “ ~((CanPlace grid n m i j (size + 1 ) c )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ ((j + size ) < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_15_3_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (CanPlace grid n m i j (size + 1 ) c )) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  (“ ((j + size ) >= m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid ))
  ||
  (“ (retval = 0) ”
  &&  “ (retval = 0) ”
  &&  “ ~((CanPlace grid n m i j (size + 1 ) c )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ ((j + size ) < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid ))
.

Definition solver_entail_wit_16_1_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((CanPlace grid n m i j (size + 1 ) c ))) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  “ (retval <> 0) ”
  &&  “ (retval = 1) ”
  &&  “ (CanPlace grid n m i j (size + 1 ) c ) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ ((j + size ) < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_16_2_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (CanPlace grid n m i j (size + 1 ) c )) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  “ (retval <> 0) ”
  &&  “ (retval = 1) ”
  &&  “ (CanPlace grid n m i j (size + 1 ) c ) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ ((j + size ) < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_entail_wit_17_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= (size + 1 )) ”
  &&  “ ((size + 1 ) <= (n - i )) ”
  &&  “ ((size + 1 ) <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (LeastLegalColor grid_2 n m i j 0 c ) ”
  &&  “ (GreedySideState grid_2 n m i j c (size + 1 ) ) ”
  &&  “ (ChosenSquareState grid_2 n m i j c (size + 1 ) ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  TT && emp 
|--
  “ (ChosenSquareState grid n m i j c (size + 1 ) ) ”
  &&  “ (GreedySideState grid n m i j c (size + 1 ) ) ”
  &&  “ ((size + 1 ) <= (n - i )) ”
  &&  emp
).

Definition solver_entail_wit_17_colour_found_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  (ChosenSquareState grid n m i j c (size + 1 ) )
.

Definition solver_entail_wit_17_colour_found_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  (GreedySideState grid n m i j c (size + 1 ) )
.

Definition solver_entail_wit_17_colour_found_split_goal_3 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 > c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  ((size + 1 ) <= (n - i ))
.

Definition solver_entail_wit_18_1_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : ((j + size ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (((@Zlength Z) (grid)) = (n * m ))) (PreH16 : (CanonicalGrid grid )) (PreH17 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH18 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH19 : (LeastLegalColor grid n m i j 0 c )) (PreH20 : (GreedySideState grid n m i j c size )) (PreH21 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (SettledSquareState grid_2 n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : ((j + size ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (((@Zlength Z) (grid)) = (n * m ))) (PreH16 : (CanonicalGrid grid )) (PreH17 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH18 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH19 : (LeastLegalColor grid n m i j 0 c )) (PreH20 : (GreedySideState grid n m i j c size )) (PreH21 : (ChosenSquareState grid n m i j c size )),
  TT && emp 
|--
  “ (SettledSquareState grid n m i j c size ) ”
  &&  emp
).

Definition solver_entail_wit_18_1_colour_found_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : ((j + size ) >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (((@Zlength Z) (grid)) = (n * m ))) (PreH16 : (CanonicalGrid grid )) (PreH17 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH18 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH19 : (LeastLegalColor grid n m i j 0 c )) (PreH20 : (GreedySideState grid n m i j c size )) (PreH21 : (ChosenSquareState grid n m i j c size )),
  (SettledSquareState grid n m i j c size )
.

Definition solver_entail_wit_18_2_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((CanPlace grid n m i j (size + 1 ) c ))) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (SettledSquareState grid_2 n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((CanPlace grid n m i j (size + 1 ) c ))) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  TT && emp 
|--
  “ (SettledSquareState grid n m i j c size ) ”
  &&  emp
).

Definition solver_entail_wit_18_2_colour_found_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((CanPlace grid n m i j (size + 1 ) c ))) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (SettledSquareState grid n m i j c size )
.

Definition solver_entail_wit_18_3_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid_2 ) ”
  &&  “ (SettledSquareState grid_2 n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  TT && emp 
|--
  “ (SettledSquareState grid n m i j c size ) ”
  &&  emp
).

Definition solver_entail_wit_18_3_colour_found_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <= c)) (PreH2 : (LeastLegalColor grid n m i (j + size ) c retval_2 )) (PreH3 : (CanonicalGrid grid )) (PreH4 : (retval <> 0)) (PreH5 : (retval = 1)) (PreH6 : (CanPlace grid n m i j (size + 1 ) c )) (PreH7 : (CanonicalGrid grid )) (PreH8 : ((j + size ) < m)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (1 <= m)) (PreH12 : (m <= 100)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= j)) (PreH16 : (j < m)) (PreH17 : (65 <= c)) (PreH18 : (c <= 90)) (PreH19 : (1 <= size)) (PreH20 : (size <= (n - i ))) (PreH21 : (size <= (m - j ))) (PreH22 : (((@Zlength Z) (grid)) = (n * m ))) (PreH23 : (CanonicalGrid grid )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH26 : (LeastLegalColor grid n m i j 0 c )) (PreH27 : (GreedySideState grid n m i j c size )) (PreH28 : (ChosenSquareState grid n m i j c size )),
  (SettledSquareState grid n m i j c size )
.

Definition solver_entail_wit_19_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (1 <= size)) (PreH12 : (size <= (n - i ))) (PreH13 : (size <= (m - j ))) (PreH14 : (((@Zlength Z) (grid)) = (n * m ))) (PreH15 : (CanonicalGrid grid )) (PreH16 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH17 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH18 : (SettledSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  EX (before: (@list Z))  (current: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (i <= i) ”
  &&  “ (i <= (i + size )) ”
  &&  “ (((@Zlength Z) (before)) = (n * m )) ”
  &&  “ (((@Zlength Z) (current)) = (n * m )) ”
  &&  “ (CanonicalGrid before ) ”
  &&  “ (CanonicalGrid current ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before ) ”
  &&  “ (SettledSquareState before n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before current m i j size c ((i - i ) * size ) ) ”
  &&  (CharArray.full g (n * m ) current )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (65 <= c)) (PreH10 : (c <= 90)) (PreH11 : (1 <= size)) (PreH12 : (size <= (n - i ))) (PreH13 : (size <= (m - j ))) (PreH14 : (((@Zlength Z) (grid)) = (n * m ))) (PreH15 : (CanonicalGrid grid )) (PreH16 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH17 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH18 : (SettledSquareState grid n m i j c size )),
  TT && emp 
|--
  EX (before: (@list Z)) ,
  “ (i <= i) ”
  &&  “ (i <= (i + size )) ”
  &&  “ (((@Zlength Z) (before)) = (n * m )) ”
  &&  “ (CanonicalGrid before ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before ) ”
  &&  “ (SettledSquareState before n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before grid m i j size c ((i - i ) * size ) ) ”
  &&  emp
).

Definition solver_entail_wit_20_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r < (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  (CharArray.full g (n * m ) current )
|--
  EX (before_2: (@list Z))  (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (i <= r) ”
  &&  “ (r < (i + size )) ”
  &&  “ (j <= j) ”
  &&  “ (j <= (j + size )) ”
  &&  “ ((j < (j + size )) -> ((0 <= ((r * m ) + j )) /\ (((r * m ) + j ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n * m )) ”
  &&  “ (((@Zlength Z) (current_2)) = (n * m )) ”
  &&  “ (CanonicalGrid before_2 ) ”
  &&  “ (CanonicalGrid current_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before_2 ) ”
  &&  “ (SettledSquareState before_2 n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before_2 current_2 m i j size c (((r - i ) * size ) + (j - j ) ) ) ”
  &&  (CharArray.full g (n * m ) current_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r < (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  TT && emp 
|--
  EX (before_2: (@list Z)) ,
  “ (j <= j) ”
  &&  “ (j <= (j + size )) ”
  &&  “ ((j < (j + size )) -> ((0 <= ((r * m ) + j )) /\ (((r * m ) + j ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n * m )) ”
  &&  “ (CanonicalGrid before_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before_2 ) ”
  &&  “ (SettledSquareState before_2 n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before_2 current m i j size c (((r - i ) * size ) + (j - j ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_21_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q >= (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  (CharArray.full g (n * m ) current )
|--
  EX (before_2: (@list Z))  (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (i <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= (i + size )) ”
  &&  “ (((@Zlength Z) (before_2)) = (n * m )) ”
  &&  “ (((@Zlength Z) (current_2)) = (n * m )) ”
  &&  “ (CanonicalGrid before_2 ) ”
  &&  “ (CanonicalGrid current_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before_2 ) ”
  &&  “ (SettledSquareState before_2 n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before_2 current_2 m i j size c (((r + 1 ) - i ) * size ) ) ”
  &&  (CharArray.full g (n * m ) current_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q >= (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  TT && emp 
|--
  EX (before_2: (@list Z)) ,
  “ (i <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= (i + size )) ”
  &&  “ (((@Zlength Z) (before_2)) = (n * m )) ”
  &&  “ (CanonicalGrid before_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before_2 ) ”
  &&  “ (SettledSquareState before_2 n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before_2 current m i j size c (((r + 1 ) - i ) * size ) ) ”
  &&  emp
).

Definition solver_entail_wit_22_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q < (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  (CharArray.full g (n * m ) ((@replace_Znth Z) (((r * m ) + q )) (c) (current)) )
|--
  EX (before_2: (@list Z))  (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (i <= r) ”
  &&  “ (r < (i + size )) ”
  &&  “ (j <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (j + size )) ”
  &&  “ (((q + 1 ) < (j + size )) -> ((0 <= ((r * m ) + (q + 1 ) )) /\ (((r * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n * m )) ”
  &&  “ (((@Zlength Z) (current_2)) = (n * m )) ”
  &&  “ (CanonicalGrid before_2 ) ”
  &&  “ (CanonicalGrid current_2 ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before_2 ) ”
  &&  “ (SettledSquareState before_2 n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before_2 current_2 m i j size c (((r - i ) * size ) + ((q + 1 ) - j ) ) ) ”
  &&  (CharArray.full g (n * m ) current_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q < (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  TT && emp 
|--
  EX (before_2: (@list Z)) ,
  “ (j <= (q + 1 )) ”
  &&  “ ((q + 1 ) <= (j + size )) ”
  &&  “ (((q + 1 ) < (j + size )) -> ((0 <= ((r * m ) + (q + 1 ) )) /\ (((r * m ) + (q + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (before_2)) = (n * m )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((r * m ) + q )) (c) (current)))) = (n * m )) ”
  &&  “ (CanonicalGrid before_2 ) ”
  &&  “ (CanonicalGrid ((@replace_Znth Z) (((r * m ) + q )) (c) (current)) ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before_2) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before_2 ) ”
  &&  “ (SettledSquareState before_2 n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before_2 ((@replace_Znth Z) (((r * m ) + q )) (c) (current)) m i j size c (((r - i ) * size ) + ((q + 1 ) - j ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_23 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (GreedyPlacementTrace n m ((i + 1 ) * m ) grid_2 ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  TT && emp 
|--
  “ (GreedyPlacementTrace n m ((i + 1 ) * m ) grid ) ”
  &&  emp
).

Definition solver_entail_wit_23_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  (GreedyPlacementTrace n m ((i + 1 ) * m ) grid )
.

Definition solver_entail_wit_24_colour_found :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r >= (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  (CharArray.full g (n * m ) current )
|--
  EX (grid: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + (j + 1 ) ) grid ) ”
  &&  (CharArray.full g (n * m ) grid )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r >= (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  TT && emp 
|--
  “ (GreedyPlacementTrace n m ((i * m ) + (j + 1 ) ) current ) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m )))) ”
  &&  emp
).

Definition solver_entail_wit_24_colour_found_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r >= (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  (GreedyPlacementTrace n m ((i * m ) + (j + 1 ) ) current )
.

Definition solver_entail_wit_24_colour_found_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (r >= (i + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r <= (i + size ))) (PreH17 : (((@Zlength Z) (before)) = (n * m ))) (PreH18 : (((@Zlength Z) (current)) = (n * m ))) (PreH19 : (CanonicalGrid before )) (PreH20 : (CanonicalGrid current )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH23 : (SettledSquareState before n m i j c size )) (PreH24 : (PaintRectanglePrefix before current m i j size c ((r - i ) * size ) )),
  (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m ))))
.

Definition solver_entail_wit_25 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (((@Zlength Z) (grid)) = (n * m ))) (PreH10 : (CanonicalGrid grid )) (PreH11 : (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid )),
  (CharArray.full g (n * m ) grid )
|--
  EX (grid_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (grid_2)) = (n * m )) ”
  &&  “ (CanonicalGrid grid_2 ) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + (j + 1 ) ) grid_2 ) ”
  &&  (CharArray.full g (n * m ) grid_2 )
) \/
(
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (((@Zlength Z) (grid)) = (n * m ))) (PreH10 : (CanonicalGrid grid )) (PreH11 : (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid )),
  TT && emp 
|--
  “ (GreedyPlacementTrace n m ((i * m ) + (j + 1 ) ) grid ) ”
  &&  “ (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m )))) ”
  &&  emp
).

Definition solver_entail_wit_25_split_goal_1 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (((@Zlength Z) (grid)) = (n * m ))) (PreH10 : (CanonicalGrid grid )) (PreH11 : (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid )),
  (GreedyPlacementTrace n m ((i * m ) + (j + 1 ) ) grid )
.

Definition solver_entail_wit_25_split_goal_2 :=
forall (n: Z) (m: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j < m)) (PreH9 : (((@Zlength Z) (grid)) = (n * m ))) (PreH10 : (CanonicalGrid grid )) (PreH11 : (GreedyPlacementTrace n m (((i * m ) + j ) + 1 ) grid )),
  (((j + 1 ) < m) -> ((0 <= ((i * m ) + (j + 1 ) )) /\ (((i * m ) + (j + 1 ) ) < (n * m ))))
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (m: Z) (g: Z) (i: Z) (grid: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (grid)) = (n * m ))) (PreH9 : (CanonicalGrid grid )) (PreH10 : (GreedyPlacementTrace n m (i * m ) grid )),
  (CharArray.full g (n * m ) grid )
|--
  EX (out: (@list (@list Z))) ,
  “ (Spec n m out ) ”
  &&  (CharArray.full g (n * m ) ((@concat Z) (out)) )
) \/
(
forall (n: Z) (m: Z) (i: Z) (grid: (@list Z))  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (grid)) = (n * m ))) (PreH9 : (CanonicalGrid grid )) (PreH10 : (GreedyPlacementTrace n m (i * m ) grid )),
  TT && emp 
|--
  EX (out: (@list (@list Z))) ,
  “ (grid = ((@concat Z) (out))) ”
  &&  “ (Spec n m out ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (flat: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (flat)) = (n * m ))) (PreH12 : (ZeroPrefix flat ((i * m ) + j ) )),
  (CharArray.full g (n * m ) flat )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (flat)) = (n * m )) ”
  &&  “ (ZeroPrefix flat ((i * m ) + j ) ) ”
  &&  (((g + (((i * m ) + j ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i g ((i * m ) + j ) 0 (n * m ) flat )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (grid: (@list Z))  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j <= m)) (PreH10 : ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m ))))) (PreH11 : (((@Zlength Z) (grid)) = (n * m ))) (PreH12 : (CanonicalGrid grid )) (PreH13 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )),
  (CharArray.full g (n * m ) grid )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ ((j < m) -> ((0 <= ((i * m ) + j )) /\ (((i * m ) + j ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  (((g + (((i * m ) + j ) * sizeof(CHAR)))) # Char  |-> (Znth ((i * m ) + j ) grid 0))
  **  (CharArray.missing_i g ((i * m ) + j ) 0 (n * m ) grid )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (t: Z) (c: Z) (grid: (@list Z)) (available: Z)  (PreH1 : (t <= 90)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= t)) (PreH11 : (t <= 91)) (PreH12 : (c = 0)) (PreH13 : (((@Zlength Z) (grid)) = (n * m ))) (PreH14 : (CanonicalGrid grid )) (PreH15 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH16 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH17 : (NoPlaceableColorBelow grid n m i j t )) (PreH18 : (65 <= available)) (PreH19 : (available <= 69)) (PreH20 : (CanPlace grid n m i j 1 available )),
  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 101) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 90) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (t <= 90) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= t) ”
  &&  “ (t <= 91) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (NoPlaceableColorBelow grid n m i j t ) ”
  &&  “ (65 <= available) ”
  &&  “ (available <= 69) ”
  &&  “ (CanPlace grid n m i j 1 available ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_partial_solve_wit_4_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z))  (PreH1 : ((j + size ) < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (((@Zlength Z) (grid)) = (n * m ))) (PreH16 : (CanonicalGrid grid )) (PreH17 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH18 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH19 : (LeastLegalColor grid n m i j 0 c )) (PreH20 : (GreedySideState grid n m i j c size )) (PreH21 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (1 <= (size + 1 )) ”
  &&  “ ((size + 1 ) <= 101) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ ((j + size ) < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_partial_solve_wit_5_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (grid: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (CanPlace grid n m i j (size + 1 ) c )) (PreH4 : (CanonicalGrid grid )) (PreH5 : ((j + size ) < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j < m)) (PreH14 : (65 <= c)) (PreH15 : (c <= 90)) (PreH16 : (1 <= size)) (PreH17 : (size <= (n - i ))) (PreH18 : (size <= (m - j ))) (PreH19 : (((@Zlength Z) (grid)) = (n * m ))) (PreH20 : (CanonicalGrid grid )) (PreH21 : (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0)) (PreH22 : (GreedyPlacementTrace n m ((i * m ) + j ) grid )) (PreH23 : (LeastLegalColor grid n m i j 0 c )) (PreH24 : (GreedySideState grid n m i j c size )) (PreH25 : (ChosenSquareState grid n m i j c size )),
  (CharArray.full g (n * m ) grid )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + size )) ”
  &&  “ ((j + size ) < m) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = 1) ”
  &&  “ (CanPlace grid n m i j (size + 1 ) c ) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ ((j + size ) < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (((@Zlength Z) (grid)) = (n * m )) ”
  &&  “ (CanonicalGrid grid ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (grid) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) grid ) ”
  &&  “ (LeastLegalColor grid n m i j 0 c ) ”
  &&  “ (GreedySideState grid n m i j c size ) ”
  &&  “ (ChosenSquareState grid n m i j c size ) ”
  &&  (CharArray.full g (n * m ) grid )
.

Definition solver_partial_solve_wit_6_colour_found :=
forall (n: Z) (m: Z) (g: Z) (i: Z) (j: Z) (c: Z) (size: Z) (r: Z) (q: Z) (before: (@list Z)) (current: (@list Z))  (PreH1 : (q < (j + size ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (0 <= j)) (PreH9 : (j < m)) (PreH10 : (65 <= c)) (PreH11 : (c <= 90)) (PreH12 : (1 <= size)) (PreH13 : (size <= (n - i ))) (PreH14 : (size <= (m - j ))) (PreH15 : (i <= r)) (PreH16 : (r < (i + size ))) (PreH17 : (j <= q)) (PreH18 : (q <= (j + size ))) (PreH19 : ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m ))))) (PreH20 : (((@Zlength Z) (before)) = (n * m ))) (PreH21 : (((@Zlength Z) (current)) = (n * m ))) (PreH22 : (CanonicalGrid before )) (PreH23 : (CanonicalGrid current )) (PreH24 : (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0)) (PreH25 : (GreedyPlacementTrace n m ((i * m ) + j ) before )) (PreH26 : (SettledSquareState before n m i j c size )) (PreH27 : (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) )),
  (CharArray.full g (n * m ) current )
|--
  “ (q < (j + size )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ (65 <= c) ”
  &&  “ (c <= 90) ”
  &&  “ (1 <= size) ”
  &&  “ (size <= (n - i )) ”
  &&  “ (size <= (m - j )) ”
  &&  “ (i <= r) ”
  &&  “ (r < (i + size )) ”
  &&  “ (j <= q) ”
  &&  “ (q <= (j + size )) ”
  &&  “ ((q < (j + size )) -> ((0 <= ((r * m ) + q )) /\ (((r * m ) + q ) < (n * m )))) ”
  &&  “ (((@Zlength Z) (before)) = (n * m )) ”
  &&  “ (((@Zlength Z) (current)) = (n * m )) ”
  &&  “ (CanonicalGrid before ) ”
  &&  “ (CanonicalGrid current ) ”
  &&  “ (((@Znth Z) (((i * m ) + j )) (before) (0)) = 0) ”
  &&  “ (GreedyPlacementTrace n m ((i * m ) + j ) before ) ”
  &&  “ (SettledSquareState before n m i j c size ) ”
  &&  “ (PaintRectanglePrefix before current m i j size c (((r - i ) * size ) + (q - j ) ) ) ”
  &&  (((g + (((r * m ) + q ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i g ((r * m ) + q ) 0 (n * m ) current )
.

Module Type VC_Correct.


Axiom proof_of_conflicts_safety_wit_1 : conflicts_safety_wit_1.
Axiom proof_of_conflicts_safety_wit_2 : conflicts_safety_wit_2.
Axiom proof_of_conflicts_safety_wit_3 : conflicts_safety_wit_3.
Axiom proof_of_conflicts_safety_wit_4 : conflicts_safety_wit_4.
Axiom proof_of_conflicts_safety_wit_5 : conflicts_safety_wit_5.
Axiom proof_of_conflicts_safety_wit_6 : conflicts_safety_wit_6.
Axiom proof_of_conflicts_safety_wit_7 : conflicts_safety_wit_7.
Axiom proof_of_conflicts_safety_wit_8 : conflicts_safety_wit_8.
Axiom proof_of_conflicts_safety_wit_9 : conflicts_safety_wit_9.
Axiom proof_of_conflicts_safety_wit_10 : conflicts_safety_wit_10.
Axiom proof_of_conflicts_safety_wit_11 : conflicts_safety_wit_11.
Axiom proof_of_conflicts_safety_wit_12 : conflicts_safety_wit_12.
Axiom proof_of_conflicts_safety_wit_13 : conflicts_safety_wit_13.
Axiom proof_of_conflicts_safety_wit_14 : conflicts_safety_wit_14.
Axiom proof_of_conflicts_safety_wit_15 : conflicts_safety_wit_15.
Axiom proof_of_conflicts_safety_wit_16 : conflicts_safety_wit_16.
Axiom proof_of_conflicts_safety_wit_17 : conflicts_safety_wit_17.
Axiom proof_of_conflicts_safety_wit_18 : conflicts_safety_wit_18.
Axiom proof_of_conflicts_safety_wit_19 : conflicts_safety_wit_19.
Axiom proof_of_conflicts_safety_wit_20 : conflicts_safety_wit_20.
Axiom proof_of_conflicts_safety_wit_21 : conflicts_safety_wit_21.
Axiom proof_of_conflicts_safety_wit_22 : conflicts_safety_wit_22.
Axiom proof_of_conflicts_safety_wit_23 : conflicts_safety_wit_23.
Axiom proof_of_conflicts_safety_wit_24 : conflicts_safety_wit_24.
Axiom proof_of_conflicts_safety_wit_25 : conflicts_safety_wit_25.
Axiom proof_of_conflicts_safety_wit_26 : conflicts_safety_wit_26.
Axiom proof_of_conflicts_safety_wit_27 : conflicts_safety_wit_27.
Axiom proof_of_conflicts_safety_wit_28 : conflicts_safety_wit_28.
Axiom proof_of_conflicts_safety_wit_29 : conflicts_safety_wit_29.
Axiom proof_of_conflicts_safety_wit_30 : conflicts_safety_wit_30.
Axiom proof_of_conflicts_safety_wit_31 : conflicts_safety_wit_31.
Axiom proof_of_conflicts_safety_wit_32 : conflicts_safety_wit_32.
Axiom proof_of_conflicts_safety_wit_33 : conflicts_safety_wit_33.
Axiom proof_of_conflicts_safety_wit_34 : conflicts_safety_wit_34.
Axiom proof_of_conflicts_safety_wit_35 : conflicts_safety_wit_35.
Axiom proof_of_conflicts_safety_wit_36 : conflicts_safety_wit_36.
Axiom proof_of_conflicts_safety_wit_37 : conflicts_safety_wit_37.
Axiom proof_of_conflicts_safety_wit_38 : conflicts_safety_wit_38.
Axiom proof_of_conflicts_safety_wit_39 : conflicts_safety_wit_39.
Axiom proof_of_conflicts_safety_wit_40 : conflicts_safety_wit_40.
Axiom proof_of_conflicts_safety_wit_41 : conflicts_safety_wit_41.
Axiom proof_of_conflicts_safety_wit_42 : conflicts_safety_wit_42.
Axiom proof_of_conflicts_safety_wit_43 : conflicts_safety_wit_43.
Axiom proof_of_conflicts_safety_wit_44 : conflicts_safety_wit_44.
Axiom proof_of_conflicts_safety_wit_45 : conflicts_safety_wit_45.
Axiom proof_of_conflicts_safety_wit_46 : conflicts_safety_wit_46.
Axiom proof_of_conflicts_safety_wit_47 : conflicts_safety_wit_47.
Axiom proof_of_conflicts_safety_wit_48 : conflicts_safety_wit_48.
Axiom proof_of_conflicts_safety_wit_49 : conflicts_safety_wit_49.
Axiom proof_of_conflicts_safety_wit_50 : conflicts_safety_wit_50.
Axiom proof_of_conflicts_safety_wit_51 : conflicts_safety_wit_51.
Axiom proof_of_conflicts_safety_wit_52 : conflicts_safety_wit_52.
Axiom proof_of_conflicts_safety_wit_53 : conflicts_safety_wit_53.
Axiom proof_of_conflicts_safety_wit_54 : conflicts_safety_wit_54.
Axiom proof_of_conflicts_safety_wit_55 : conflicts_safety_wit_55.
Axiom proof_of_conflicts_safety_wit_56 : conflicts_safety_wit_56.
Axiom proof_of_conflicts_safety_wit_57 : conflicts_safety_wit_57.
Axiom proof_of_conflicts_safety_wit_58 : conflicts_safety_wit_58.
Axiom proof_of_conflicts_safety_wit_59 : conflicts_safety_wit_59.
Axiom proof_of_conflicts_safety_wit_60 : conflicts_safety_wit_60.
Axiom proof_of_conflicts_safety_wit_61 : conflicts_safety_wit_61.
Axiom proof_of_conflicts_safety_wit_62 : conflicts_safety_wit_62.
Axiom proof_of_conflicts_safety_wit_63 : conflicts_safety_wit_63.
Axiom proof_of_conflicts_safety_wit_64 : conflicts_safety_wit_64.
Axiom proof_of_conflicts_safety_wit_65 : conflicts_safety_wit_65.
Axiom proof_of_conflicts_safety_wit_66 : conflicts_safety_wit_66.
Axiom proof_of_conflicts_safety_wit_67 : conflicts_safety_wit_67.
Axiom proof_of_conflicts_safety_wit_68 : conflicts_safety_wit_68.
Axiom proof_of_conflicts_safety_wit_69 : conflicts_safety_wit_69.
Axiom proof_of_conflicts_safety_wit_70 : conflicts_safety_wit_70.
Axiom proof_of_conflicts_safety_wit_71 : conflicts_safety_wit_71.
Axiom proof_of_conflicts_safety_wit_72 : conflicts_safety_wit_72.
Axiom proof_of_conflicts_safety_wit_73 : conflicts_safety_wit_73.
Axiom proof_of_conflicts_safety_wit_74 : conflicts_safety_wit_74.
Axiom proof_of_conflicts_safety_wit_75 : conflicts_safety_wit_75.
Axiom proof_of_conflicts_safety_wit_76 : conflicts_safety_wit_76.
Axiom proof_of_conflicts_safety_wit_77 : conflicts_safety_wit_77.
Axiom proof_of_conflicts_safety_wit_78 : conflicts_safety_wit_78.
Axiom proof_of_conflicts_safety_wit_79 : conflicts_safety_wit_79.
Axiom proof_of_conflicts_safety_wit_80 : conflicts_safety_wit_80.
Axiom proof_of_conflicts_safety_wit_81 : conflicts_safety_wit_81.
Axiom proof_of_conflicts_safety_wit_82 : conflicts_safety_wit_82.
Axiom proof_of_conflicts_safety_wit_83 : conflicts_safety_wit_83.
Axiom proof_of_conflicts_safety_wit_84 : conflicts_safety_wit_84.
Axiom proof_of_conflicts_safety_wit_85 : conflicts_safety_wit_85.
Axiom proof_of_conflicts_safety_wit_86 : conflicts_safety_wit_86.
Axiom proof_of_conflicts_safety_wit_87 : conflicts_safety_wit_87.
Axiom proof_of_conflicts_safety_wit_88 : conflicts_safety_wit_88.
Axiom proof_of_conflicts_safety_wit_89 : conflicts_safety_wit_89.
Axiom proof_of_conflicts_safety_wit_90 : conflicts_safety_wit_90.
Axiom proof_of_conflicts_safety_wit_91 : conflicts_safety_wit_91.
Axiom proof_of_conflicts_safety_wit_92 : conflicts_safety_wit_92.
Axiom proof_of_conflicts_safety_wit_93 : conflicts_safety_wit_93.
Axiom proof_of_conflicts_safety_wit_94 : conflicts_safety_wit_94.
Axiom proof_of_conflicts_safety_wit_95 : conflicts_safety_wit_95.
Axiom proof_of_conflicts_safety_wit_96 : conflicts_safety_wit_96.
Axiom proof_of_conflicts_safety_wit_97 : conflicts_safety_wit_97.
Axiom proof_of_conflicts_safety_wit_98 : conflicts_safety_wit_98.
Axiom proof_of_conflicts_safety_wit_99 : conflicts_safety_wit_99.
Axiom proof_of_conflicts_safety_wit_100 : conflicts_safety_wit_100.
Axiom proof_of_conflicts_safety_wit_101 : conflicts_safety_wit_101.
Axiom proof_of_conflicts_safety_wit_102 : conflicts_safety_wit_102.
Axiom proof_of_conflicts_safety_wit_103 : conflicts_safety_wit_103.
Axiom proof_of_conflicts_safety_wit_104 : conflicts_safety_wit_104.
Axiom proof_of_conflicts_safety_wit_105 : conflicts_safety_wit_105.
Axiom proof_of_conflicts_safety_wit_106 : conflicts_safety_wit_106.
Axiom proof_of_conflicts_safety_wit_107 : conflicts_safety_wit_107.
Axiom proof_of_conflicts_safety_wit_108 : conflicts_safety_wit_108.
Axiom proof_of_conflicts_safety_wit_109 : conflicts_safety_wit_109.
Axiom proof_of_conflicts_safety_wit_110 : conflicts_safety_wit_110.
Axiom proof_of_conflicts_safety_wit_111 : conflicts_safety_wit_111.
Axiom proof_of_conflicts_safety_wit_112 : conflicts_safety_wit_112.
Axiom proof_of_conflicts_safety_wit_113 : conflicts_safety_wit_113.
Axiom proof_of_conflicts_safety_wit_114 : conflicts_safety_wit_114.
Axiom proof_of_conflicts_safety_wit_115 : conflicts_safety_wit_115.
Axiom proof_of_conflicts_safety_wit_116 : conflicts_safety_wit_116.
Axiom proof_of_conflicts_safety_wit_117 : conflicts_safety_wit_117.
Axiom proof_of_conflicts_safety_wit_118 : conflicts_safety_wit_118.
Axiom proof_of_conflicts_safety_wit_119 : conflicts_safety_wit_119.
Axiom proof_of_conflicts_safety_wit_120 : conflicts_safety_wit_120.
Axiom proof_of_conflicts_safety_wit_121 : conflicts_safety_wit_121.
Axiom proof_of_conflicts_safety_wit_122 : conflicts_safety_wit_122.
Axiom proof_of_conflicts_safety_wit_123 : conflicts_safety_wit_123.
Axiom proof_of_conflicts_safety_wit_124 : conflicts_safety_wit_124.
Axiom proof_of_conflicts_safety_wit_125 : conflicts_safety_wit_125.
Axiom proof_of_conflicts_safety_wit_126 : conflicts_safety_wit_126.
Axiom proof_of_conflicts_safety_wit_127 : conflicts_safety_wit_127.
Axiom proof_of_conflicts_safety_wit_128 : conflicts_safety_wit_128.
Axiom proof_of_conflicts_safety_wit_129 : conflicts_safety_wit_129.
Axiom proof_of_conflicts_safety_wit_130 : conflicts_safety_wit_130.
Axiom proof_of_conflicts_safety_wit_131 : conflicts_safety_wit_131.
Axiom proof_of_conflicts_safety_wit_132 : conflicts_safety_wit_132.
Axiom proof_of_conflicts_safety_wit_133 : conflicts_safety_wit_133.
Axiom proof_of_conflicts_safety_wit_134 : conflicts_safety_wit_134.
Axiom proof_of_conflicts_safety_wit_135 : conflicts_safety_wit_135.
Axiom proof_of_conflicts_safety_wit_136 : conflicts_safety_wit_136.
Axiom proof_of_conflicts_entail_wit_1 : conflicts_entail_wit_1.
Axiom proof_of_conflicts_return_wit_1 : conflicts_return_wit_1.
Axiom proof_of_conflicts_return_wit_2 : conflicts_return_wit_2.
Axiom proof_of_conflicts_return_wit_3 : conflicts_return_wit_3.
Axiom proof_of_conflicts_return_wit_4 : conflicts_return_wit_4.
Axiom proof_of_conflicts_return_wit_5 : conflicts_return_wit_5.
Axiom proof_of_conflicts_return_wit_6 : conflicts_return_wit_6.
Axiom proof_of_conflicts_return_wit_7 : conflicts_return_wit_7.
Axiom proof_of_conflicts_return_wit_8 : conflicts_return_wit_8.
Axiom proof_of_conflicts_return_wit_9 : conflicts_return_wit_9.
Axiom proof_of_conflicts_return_wit_10 : conflicts_return_wit_10.
Axiom proof_of_conflicts_return_wit_11 : conflicts_return_wit_11.
Axiom proof_of_conflicts_return_wit_12 : conflicts_return_wit_12.
Axiom proof_of_conflicts_return_wit_13 : conflicts_return_wit_13.
Axiom proof_of_conflicts_return_wit_14 : conflicts_return_wit_14.
Axiom proof_of_conflicts_return_wit_15 : conflicts_return_wit_15.
Axiom proof_of_conflicts_return_wit_16 : conflicts_return_wit_16.
Axiom proof_of_conflicts_return_wit_17 : conflicts_return_wit_17.
Axiom proof_of_conflicts_return_wit_18 : conflicts_return_wit_18.
Axiom proof_of_conflicts_return_wit_19 : conflicts_return_wit_19.
Axiom proof_of_conflicts_return_wit_20 : conflicts_return_wit_20.
Axiom proof_of_conflicts_return_wit_21 : conflicts_return_wit_21.
Axiom proof_of_conflicts_return_wit_22 : conflicts_return_wit_22.
Axiom proof_of_conflicts_return_wit_23 : conflicts_return_wit_23.
Axiom proof_of_conflicts_return_wit_24 : conflicts_return_wit_24.
Axiom proof_of_conflicts_return_wit_25 : conflicts_return_wit_25.
Axiom proof_of_conflicts_return_wit_26 : conflicts_return_wit_26.
Axiom proof_of_conflicts_return_wit_27 : conflicts_return_wit_27.
Axiom proof_of_conflicts_return_wit_28 : conflicts_return_wit_28.
Axiom proof_of_conflicts_return_wit_29 : conflicts_return_wit_29.
Axiom proof_of_conflicts_return_wit_30 : conflicts_return_wit_30.
Axiom proof_of_conflicts_return_wit_31 : conflicts_return_wit_31.
Axiom proof_of_conflicts_return_wit_32 : conflicts_return_wit_32.
Axiom proof_of_conflicts_return_wit_33 : conflicts_return_wit_33.
Axiom proof_of_conflicts_return_wit_34 : conflicts_return_wit_34.
Axiom proof_of_conflicts_return_wit_35 : conflicts_return_wit_35.
Axiom proof_of_conflicts_return_wit_36 : conflicts_return_wit_36.
Axiom proof_of_conflicts_return_wit_37 : conflicts_return_wit_37.
Axiom proof_of_conflicts_return_wit_38 : conflicts_return_wit_38.
Axiom proof_of_conflicts_return_wit_39 : conflicts_return_wit_39.
Axiom proof_of_conflicts_return_wit_40 : conflicts_return_wit_40.
Axiom proof_of_conflicts_return_wit_41 : conflicts_return_wit_41.
Axiom proof_of_conflicts_return_wit_42 : conflicts_return_wit_42.
Axiom proof_of_conflicts_return_wit_43 : conflicts_return_wit_43.
Axiom proof_of_conflicts_return_wit_44 : conflicts_return_wit_44.
Axiom proof_of_conflicts_return_wit_45 : conflicts_return_wit_45.
Axiom proof_of_conflicts_return_wit_46 : conflicts_return_wit_46.
Axiom proof_of_conflicts_return_wit_47 : conflicts_return_wit_47.
Axiom proof_of_conflicts_return_wit_48 : conflicts_return_wit_48.
Axiom proof_of_conflicts_return_wit_49 : conflicts_return_wit_49.
Axiom proof_of_conflicts_return_wit_50 : conflicts_return_wit_50.
Axiom proof_of_conflicts_return_wit_51 : conflicts_return_wit_51.
Axiom proof_of_conflicts_return_wit_52 : conflicts_return_wit_52.
Axiom proof_of_conflicts_return_wit_53 : conflicts_return_wit_53.
Axiom proof_of_conflicts_return_wit_54 : conflicts_return_wit_54.
Axiom proof_of_conflicts_return_wit_55 : conflicts_return_wit_55.
Axiom proof_of_conflicts_partial_solve_wit_1 : conflicts_partial_solve_wit_1.
Axiom proof_of_conflicts_partial_solve_wit_2 : conflicts_partial_solve_wit_2.
Axiom proof_of_conflicts_partial_solve_wit_3 : conflicts_partial_solve_wit_3.
Axiom proof_of_conflicts_partial_solve_wit_4 : conflicts_partial_solve_wit_4.
Axiom proof_of_conflicts_partial_solve_wit_5 : conflicts_partial_solve_wit_5.
Axiom proof_of_conflicts_partial_solve_wit_6 : conflicts_partial_solve_wit_6.
Axiom proof_of_conflicts_partial_solve_wit_7 : conflicts_partial_solve_wit_7.
Axiom proof_of_conflicts_partial_solve_wit_8 : conflicts_partial_solve_wit_8.
Axiom proof_of_conflicts_partial_solve_wit_9 : conflicts_partial_solve_wit_9.
Axiom proof_of_conflicts_partial_solve_wit_10 : conflicts_partial_solve_wit_10.
Axiom proof_of_conflicts_partial_solve_wit_11 : conflicts_partial_solve_wit_11.
Axiom proof_of_conflicts_partial_solve_wit_12 : conflicts_partial_solve_wit_12.
Axiom proof_of_conflicts_partial_solve_wit_13 : conflicts_partial_solve_wit_13.
Axiom proof_of_conflicts_partial_solve_wit_14 : conflicts_partial_solve_wit_14.
Axiom proof_of_conflicts_partial_solve_wit_15 : conflicts_partial_solve_wit_15.
Axiom proof_of_cell_colour_safety_wit_1 : cell_colour_safety_wit_1.
Axiom proof_of_cell_colour_safety_wit_2 : cell_colour_safety_wit_2.
Axiom proof_of_cell_colour_safety_wit_3 : cell_colour_safety_wit_3.
Axiom proof_of_cell_colour_safety_wit_4 : cell_colour_safety_wit_4.
Axiom proof_of_cell_colour_safety_wit_5 : cell_colour_safety_wit_5.
Axiom proof_of_cell_colour_safety_wit_6 : cell_colour_safety_wit_6.
Axiom proof_of_cell_colour_safety_wit_7 : cell_colour_safety_wit_7.
Axiom proof_of_cell_colour_entail_wit_1 : cell_colour_entail_wit_1.
Axiom proof_of_cell_colour_entail_wit_2 : cell_colour_entail_wit_2.
Axiom proof_of_cell_colour_return_wit_1 : cell_colour_return_wit_1.
Axiom proof_of_cell_colour_return_wit_2 : cell_colour_return_wit_2.
Axiom proof_of_cell_colour_partial_solve_wit_1 : cell_colour_partial_solve_wit_1.
Axiom proof_of_can_place_safety_wit_1 : can_place_safety_wit_1.
Axiom proof_of_can_place_safety_wit_2 : can_place_safety_wit_2.
Axiom proof_of_can_place_safety_wit_3 : can_place_safety_wit_3.
Axiom proof_of_can_place_safety_wit_4 : can_place_safety_wit_4.
Axiom proof_of_can_place_safety_wit_5 : can_place_safety_wit_5.
Axiom proof_of_can_place_safety_wit_6 : can_place_safety_wit_6.
Axiom proof_of_can_place_safety_wit_7 : can_place_safety_wit_7.
Axiom proof_of_can_place_safety_wit_8 : can_place_safety_wit_8.
Axiom proof_of_can_place_safety_wit_9 : can_place_safety_wit_9.
Axiom proof_of_can_place_safety_wit_10 : can_place_safety_wit_10.
Axiom proof_of_can_place_safety_wit_11 : can_place_safety_wit_11.
Axiom proof_of_can_place_safety_wit_12 : can_place_safety_wit_12.
Axiom proof_of_can_place_safety_wit_13 : can_place_safety_wit_13.
Axiom proof_of_can_place_safety_wit_14 : can_place_safety_wit_14.
Axiom proof_of_can_place_safety_wit_15 : can_place_safety_wit_15.
Axiom proof_of_can_place_safety_wit_16 : can_place_safety_wit_16.
Axiom proof_of_can_place_safety_wit_17 : can_place_safety_wit_17.
Axiom proof_of_can_place_safety_wit_18 : can_place_safety_wit_18.
Axiom proof_of_can_place_safety_wit_19 : can_place_safety_wit_19.
Axiom proof_of_can_place_safety_wit_20 : can_place_safety_wit_20.
Axiom proof_of_can_place_safety_wit_21 : can_place_safety_wit_21.
Axiom proof_of_can_place_safety_wit_22 : can_place_safety_wit_22.
Axiom proof_of_can_place_safety_wit_23 : can_place_safety_wit_23.
Axiom proof_of_can_place_safety_wit_24 : can_place_safety_wit_24.
Axiom proof_of_can_place_safety_wit_25 : can_place_safety_wit_25.
Axiom proof_of_can_place_safety_wit_26 : can_place_safety_wit_26.
Axiom proof_of_can_place_safety_wit_27 : can_place_safety_wit_27.
Axiom proof_of_can_place_safety_wit_28 : can_place_safety_wit_28.
Axiom proof_of_can_place_safety_wit_29 : can_place_safety_wit_29.
Axiom proof_of_can_place_safety_wit_30 : can_place_safety_wit_30.
Axiom proof_of_can_place_safety_wit_31 : can_place_safety_wit_31.
Axiom proof_of_can_place_safety_wit_32 : can_place_safety_wit_32.
Axiom proof_of_can_place_safety_wit_33 : can_place_safety_wit_33.
Axiom proof_of_can_place_safety_wit_34 : can_place_safety_wit_34.
Axiom proof_of_can_place_safety_wit_35 : can_place_safety_wit_35.
Axiom proof_of_can_place_safety_wit_36 : can_place_safety_wit_36.
Axiom proof_of_can_place_safety_wit_37 : can_place_safety_wit_37.
Axiom proof_of_can_place_safety_wit_38 : can_place_safety_wit_38.
Axiom proof_of_can_place_safety_wit_39 : can_place_safety_wit_39.
Axiom proof_of_can_place_safety_wit_40 : can_place_safety_wit_40.
Axiom proof_of_can_place_safety_wit_41 : can_place_safety_wit_41.
Axiom proof_of_can_place_safety_wit_42 : can_place_safety_wit_42.
Axiom proof_of_can_place_safety_wit_43 : can_place_safety_wit_43.
Axiom proof_of_can_place_safety_wit_44 : can_place_safety_wit_44.
Axiom proof_of_can_place_safety_wit_45 : can_place_safety_wit_45.
Axiom proof_of_can_place_safety_wit_46 : can_place_safety_wit_46.
Axiom proof_of_can_place_safety_wit_47 : can_place_safety_wit_47.
Axiom proof_of_can_place_safety_wit_48 : can_place_safety_wit_48.
Axiom proof_of_can_place_safety_wit_49 : can_place_safety_wit_49.
Axiom proof_of_can_place_safety_wit_50 : can_place_safety_wit_50.
Axiom proof_of_can_place_safety_wit_51 : can_place_safety_wit_51.
Axiom proof_of_can_place_safety_wit_52 : can_place_safety_wit_52.
Axiom proof_of_can_place_safety_wit_53 : can_place_safety_wit_53.
Axiom proof_of_can_place_safety_wit_54 : can_place_safety_wit_54.
Axiom proof_of_can_place_safety_wit_55 : can_place_safety_wit_55.
Axiom proof_of_can_place_safety_wit_56 : can_place_safety_wit_56.
Axiom proof_of_can_place_safety_wit_57 : can_place_safety_wit_57.
Axiom proof_of_can_place_safety_wit_58 : can_place_safety_wit_58.
Axiom proof_of_can_place_safety_wit_59 : can_place_safety_wit_59.
Axiom proof_of_can_place_safety_wit_60 : can_place_safety_wit_60.
Axiom proof_of_can_place_safety_wit_61 : can_place_safety_wit_61.
Axiom proof_of_can_place_safety_wit_62 : can_place_safety_wit_62.
Axiom proof_of_can_place_safety_wit_63 : can_place_safety_wit_63.
Axiom proof_of_can_place_safety_wit_64 : can_place_safety_wit_64.
Axiom proof_of_can_place_entail_wit_1 : can_place_entail_wit_1.
Axiom proof_of_can_place_entail_wit_2 : can_place_entail_wit_2.
Axiom proof_of_can_place_entail_wit_3 : can_place_entail_wit_3.
Axiom proof_of_can_place_entail_wit_4 : can_place_entail_wit_4.
Axiom proof_of_can_place_entail_wit_5 : can_place_entail_wit_5.
Axiom proof_of_can_place_entail_wit_6_1 : can_place_entail_wit_6_1.
Axiom proof_of_can_place_entail_wit_6_2 : can_place_entail_wit_6_2.
Axiom proof_of_can_place_entail_wit_6_3 : can_place_entail_wit_6_3.
Axiom proof_of_can_place_entail_wit_6_4 : can_place_entail_wit_6_4.
Axiom proof_of_can_place_entail_wit_7 : can_place_entail_wit_7.
Axiom proof_of_can_place_entail_wit_8_1 : can_place_entail_wit_8_1.
Axiom proof_of_can_place_entail_wit_8_2 : can_place_entail_wit_8_2.
Axiom proof_of_can_place_entail_wit_8_3 : can_place_entail_wit_8_3.
Axiom proof_of_can_place_entail_wit_8_4 : can_place_entail_wit_8_4.
Axiom proof_of_can_place_return_wit_1 : can_place_return_wit_1.
Axiom proof_of_can_place_return_wit_2 : can_place_return_wit_2.
Axiom proof_of_can_place_return_wit_3 : can_place_return_wit_3.
Axiom proof_of_can_place_return_wit_4 : can_place_return_wit_4.
Axiom proof_of_can_place_return_wit_5 : can_place_return_wit_5.
Axiom proof_of_can_place_return_wit_6 : can_place_return_wit_6.
Axiom proof_of_can_place_return_wit_7 : can_place_return_wit_7.
Axiom proof_of_can_place_return_wit_8 : can_place_return_wit_8.
Axiom proof_of_can_place_return_wit_9 : can_place_return_wit_9.
Axiom proof_of_can_place_return_wit_10 : can_place_return_wit_10.
Axiom proof_of_can_place_partial_solve_wit_1 : can_place_partial_solve_wit_1.
Axiom proof_of_can_place_partial_solve_wit_2 : can_place_partial_solve_wit_2.
Axiom proof_of_can_place_partial_solve_wit_3 : can_place_partial_solve_wit_3.
Axiom proof_of_can_place_partial_solve_wit_4 : can_place_partial_solve_wit_4.
Axiom proof_of_can_place_partial_solve_wit_5 : can_place_partial_solve_wit_5.
Axiom proof_of_can_place_partial_solve_wit_6 : can_place_partial_solve_wit_6.
Axiom proof_of_can_place_partial_solve_wit_7 : can_place_partial_solve_wit_7.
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
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23_colour_found : solver_safety_wit_23_colour_found.
Axiom proof_of_solver_safety_wit_24_colour_found : solver_safety_wit_24_colour_found.
Axiom proof_of_solver_safety_wit_25_colour_found : solver_safety_wit_25_colour_found.
Axiom proof_of_solver_safety_wit_26_colour_found : solver_safety_wit_26_colour_found.
Axiom proof_of_solver_safety_wit_27_colour_found : solver_safety_wit_27_colour_found.
Axiom proof_of_solver_safety_wit_28_colour_found : solver_safety_wit_28_colour_found.
Axiom proof_of_solver_safety_wit_29_colour_found : solver_safety_wit_29_colour_found.
Axiom proof_of_solver_safety_wit_30_colour_found : solver_safety_wit_30_colour_found.
Axiom proof_of_solver_safety_wit_31_colour_found : solver_safety_wit_31_colour_found.
Axiom proof_of_solver_safety_wit_32_colour_found : solver_safety_wit_32_colour_found.
Axiom proof_of_solver_safety_wit_33_colour_found : solver_safety_wit_33_colour_found.
Axiom proof_of_solver_safety_wit_34_colour_found : solver_safety_wit_34_colour_found.
Axiom proof_of_solver_safety_wit_35_colour_found : solver_safety_wit_35_colour_found.
Axiom proof_of_solver_safety_wit_36_colour_found : solver_safety_wit_36_colour_found.
Axiom proof_of_solver_safety_wit_37_colour_found : solver_safety_wit_37_colour_found.
Axiom proof_of_solver_safety_wit_38_colour_found : solver_safety_wit_38_colour_found.
Axiom proof_of_solver_safety_wit_39_colour_found : solver_safety_wit_39_colour_found.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42_colour_found : solver_safety_wit_42_colour_found.
Axiom proof_of_solver_safety_wit_43_colour_found : solver_safety_wit_43_colour_found.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2_colour_found : solver_entail_wit_12_2_colour_found.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14_colour_found : solver_entail_wit_14_colour_found.
Axiom proof_of_solver_entail_wit_15_1_colour_found : solver_entail_wit_15_1_colour_found.
Axiom proof_of_solver_entail_wit_15_2_colour_found : solver_entail_wit_15_2_colour_found.
Axiom proof_of_solver_entail_wit_15_3_colour_found : solver_entail_wit_15_3_colour_found.
Axiom proof_of_solver_entail_wit_16_1_colour_found : solver_entail_wit_16_1_colour_found.
Axiom proof_of_solver_entail_wit_16_2_colour_found : solver_entail_wit_16_2_colour_found.
Axiom proof_of_solver_entail_wit_17_colour_found : solver_entail_wit_17_colour_found.
Axiom proof_of_solver_entail_wit_18_1_colour_found : solver_entail_wit_18_1_colour_found.
Axiom proof_of_solver_entail_wit_18_2_colour_found : solver_entail_wit_18_2_colour_found.
Axiom proof_of_solver_entail_wit_18_3_colour_found : solver_entail_wit_18_3_colour_found.
Axiom proof_of_solver_entail_wit_19_colour_found : solver_entail_wit_19_colour_found.
Axiom proof_of_solver_entail_wit_20_colour_found : solver_entail_wit_20_colour_found.
Axiom proof_of_solver_entail_wit_21_colour_found : solver_entail_wit_21_colour_found.
Axiom proof_of_solver_entail_wit_22_colour_found : solver_entail_wit_22_colour_found.
Axiom proof_of_solver_entail_wit_23 : solver_entail_wit_23.
Axiom proof_of_solver_entail_wit_24_colour_found : solver_entail_wit_24_colour_found.
Axiom proof_of_solver_entail_wit_25 : solver_entail_wit_25.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4_colour_found : solver_partial_solve_wit_4_colour_found.
Axiom proof_of_solver_partial_solve_wit_5_colour_found : solver_partial_solve_wit_5_colour_found.
Axiom proof_of_solver_partial_solve_wit_6_colour_found : solver_partial_solve_wit_6_colour_found.

End VC_Correct.
