From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.catalan_numbers.catalan_numbers_lib.
Local Open Scope sac.

Module Specs.
Module solve.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun n =>
  (“ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  emp))
  (fun n retval =>
  (“ (StackSequenceCount n retval ) ”
  &&  emp))
  F.
End solve.
Module id.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as x), (_ as y))) =>
  (“ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= n) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= (n + 1 )) ”
  &&  emp))
  (fun '((_ as n), ((_ as x), (_ as y))) retval =>
  (“ (retval = ((x * (n + 1 ) ) + y )) ”
  &&  emp))
  F.
End id.
End Specs.

Module FnPtrSpec.
Module solve.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve" ) ) Specs.solve.default.
End solve.
Module id.
Definition default : Assertion :=
  func_ptr_spec ( &( "id" ) ) Specs.id.default.
End id.
End FnPtrSpec.

(*----- Function id -----*)

Definition id_safety_wit_1 :=
forall (n: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (0 <= x)) (PreH4 : (x <= n)) (PreH5 : (0 <= y)) (PreH6 : (y <= (n + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (((x * (n + 1 ) ) + y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((x * (n + 1 ) ) + y )) ”
.

Definition id_safety_wit_2 :=
forall (n: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (0 <= x)) (PreH4 : (x <= n)) (PreH5 : (0 <= y)) (PreH6 : (y <= (n + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((x * (n + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x * (n + 1 ) )) ”
.

Definition id_safety_wit_3 :=
forall (n: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (0 <= x)) (PreH4 : (x <= n)) (PreH5 : (0 <= y)) (PreH6 : (y <= (n + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition id_safety_wit_4 :=
forall (n: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (0 <= x)) (PreH4 : (x <= n)) (PreH5 : (0 <= y)) (PreH6 : (y <= (n + 1 ))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition id_return_wit_1 :=
forall (n: Z) (x: Z) (y: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (0 <= x)) (PreH4 : (x <= n)) (PreH5 : (0 <= y)) (PreH6 : (y <= (n + 1 ))),
  TT && emp 
|--
  “ (((x * (n + 1 ) ) + y ) = ((x * (n + 1 ) ) + y )) ”
  &&  emp
.

(*----- Function solve -----*)

Definition solve_safety_wit_1 :=
forall (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "f" ) ) 64 )
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_2 :=
forall (n: Z) (table: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (StackTablePrefix n table (i * (n + 1 ) ) )) (PreH7 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < (i * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "f" ) ) 0 (i * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) (i * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_3 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= j)) (PreH7 : (j <= (n + 1 ))) (PreH8 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH9 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_4 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (i = 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_5 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i <> 0)) (PreH2 : (j <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH10 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_safety_wit_6 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = 0)) (PreH7 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH8 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH10 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH11 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH12 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solve_safety_wit_7 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = 0)) (PreH7 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH8 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH10 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH11 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH12 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solve_safety_wit_8 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = 0)) (PreH7 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH8 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH10 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH11 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH12 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_9 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = 0)) (PreH7 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH8 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH10 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH11 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH12 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_10 :=
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) )) ”
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) )) ”
).

Definition solve_safety_wit_10_split_goal_1 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) ) <= INT_MAX) ”
.

Definition solve_safety_wit_10_split_goal_2 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((INT_MIN) <= ((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) )) ”
.

Definition solve_safety_wit_11 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH13 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH15 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solve_safety_wit_12 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH13 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH15 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solve_safety_wit_13 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH13 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH15 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_14 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH13 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH15 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_15 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH10 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH12 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH13 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH14 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH15 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH16 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition solve_safety_wit_16 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH10 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH12 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH13 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH14 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH15 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH16 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_17 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (i = 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solve_safety_wit_18 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (i = 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_19 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = 0)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH13 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) ((Znth (retval_2 - 0 ) table 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solve_safety_wit_20 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = 0)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH13 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) ((Znth (retval_2 - 0 ) table 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_21 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solve_safety_wit_22 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_23 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= j)) (PreH7 : (j <= (n + 1 ))) (PreH8 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH9 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solve_safety_wit_24 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= j)) (PreH7 : (j <= (n + 1 ))) (PreH8 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH9 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solve_safety_wit_25 :=
forall (n: Z) (table: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (0 <= (n * (n + 1 ) ))) (PreH4 : ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH5 : (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) )),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solve_entail_wit_1 :=
(
forall (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)),
  (IntArray.undef_full ( &( "f" ) ) 64 )
|--
  EX (table: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table (0 * (n + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < (0 * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 (0 * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) (0 * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)),
  (IntArray.undef_full ( &( "f" ) ) 64 )
|--
  EX (table: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table (0 * (n + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < (0 * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 (0 * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) (0 * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
).

Definition solve_entail_wit_2 :=
(
forall (n: Z) (table: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (StackTablePrefix n table (i * (n + 1 ) ) )) (PreH7 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < (i * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (i * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) (i * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + 0 ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + 0 ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + 0 ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + 0 ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z)  (PreH1 : (i <= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (StackTablePrefix n table (i * (n + 1 ) ) )) (PreH7 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < (i * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (i * (n + 1 ) ) table )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + 0 ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + 0 ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + 0 ) table_2 )
).

Definition solve_entail_wit_3 :=
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  TT && emp 
|--
  “ ((((i - 1 ) * (n + 1 ) ) + (0 + 1 ) ) < ((i * (n + 1 ) ) + 0 )) ”
  &&  “ (((i * (n + 1 ) ) + 0 ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition solve_entail_wit_3_split_goal_1 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((((i - 1 ) * (n + 1 ) ) + (0 + 1 ) ) < ((i * (n + 1 ) ) + 0 ))
.

Definition solve_entail_wit_3_split_goal_2 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j = 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (((i * (n + 1 ) ) + 0 ) < ((n + 1 ) * (n + 1 ) ))
.

Definition solve_entail_wit_4 :=
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  TT && emp 
|--
  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  emp
).

Definition solve_entail_wit_4_split_goal_1 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))
.

Definition solve_entail_wit_4_split_goal_2 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j <> 0)) (PreH2 : (i <> 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))
.

Definition solve_entail_wit_5_1 :=
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (i = 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + (j + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + (j + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + (j + 1 ) ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + (j + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (i = 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (1) ((@nil Z))))) )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + (j + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + (j + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + (j + 1 ) ) table_2 )
).

Definition solve_entail_wit_5_2 :=
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = 0)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH13 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) ((Znth (retval_2 - 0 ) table 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + (j + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + (j + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + (j + 1 ) ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + (j + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = 0)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH13 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) ((Znth (retval_2 - 0 ) table 0)) ((@nil Z))))) )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + (j + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + (j + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + (j + 1 ) ) table_2 )
).

Definition solve_entail_wit_5_3 :=
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "f" ) ) (((i * (n + 1 ) ) + j ) + 1 ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + (j + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + (j + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + (j + 1 ) ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + (j + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (((i * (n + 1 ) ) + j ) + 1 ) ((@app Z) (table) (((@cons Z) (((Znth (retval_2 - 0 ) table 0) + (Znth (retval_3 - 0 ) table 0) )) ((@nil Z))))) )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i * (n + 1 ) ) + (j + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + (j + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + (j + 1 ) ) table_2 )
).

Definition solve_entail_wit_6 :=
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= j)) (PreH7 : (j <= (n + 1 ))) (PreH8 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH9 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i + 1 ) * (n + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i + 1 ) * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i + 1 ) * (n + 1 ) ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i + 1 ) * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (j > n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= j)) (PreH7 : (j <= (n + 1 ))) (PreH8 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH9 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table_2 ((i + 1 ) * (n + 1 ) ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i + 1 ) * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table_2 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table_2 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i + 1 ) * (n + 1 ) ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i + 1 ) * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
).

Definition solve_entail_wit_7 :=
(
forall (n: Z) (table: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (StackTablePrefix n table (i * (n + 1 ) ) )) (PreH7 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < (i * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (i * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) (i * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (StackSequenceCount n (Znth (n * (n + 1 ) ) table_2 0) ) ”
  &&  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table_2 )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (i: Z)  (PreH1 : (i > n)) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n + 1 ))) (PreH6 : (StackTablePrefix n table (i * (n + 1 ) ) )) (PreH7 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < (i * (n + 1 ) ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 (i * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) (i * (n + 1 ) ) ((n + 1 ) * (n + 1 ) ) )
|--
  EX (table_2: (@list Z)) ,
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (StackSequenceCount n (Znth (n * (n + 1 ) ) table_2 0) ) ”
  &&  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table_2 )
).

Definition solve_entail_wit_8 :=
(
forall (n: Z) (table: (@list Z)) (retval: Z)  (PreH1 : (retval = ((n * (n + 1 ) ) + 0 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) )),
  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (StackSequenceCount n (Znth retval table 0) ) ”
  &&  (IntArray.undef_full ( &( "f" ) ) 64 )
) \/
(
forall (n: Z) (table: (@list Z)) (retval: Z)  (PreH1 : (retval = ((n * (n + 1 ) ) + 0 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) )),
  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (StackSequenceCount n (Znth ((n * (n + 1 ) ) + 0 ) table 0) ) ”
  &&  (IntArray.undef_full ( &( "f" ) ) 64 )
).

Definition solve_entail_wit_8_split_goal_1 :=
forall (n: Z) (table: (@list Z)) (retval: Z)  (PreH1 : (retval = ((n * (n + 1 ) ) + 0 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) )),
  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (StackSequenceCount n (Znth ((n * (n + 1 ) ) + 0 ) table 0) ) ”
.

Definition solve_entail_wit_8_split_goal_spatial :=
forall (n: Z) (table: (@list Z)) (retval: Z)  (PreH1 : (retval = ((n * (n + 1 ) ) + 0 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) )),
  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  (IntArray.undef_full ( &( "f" ) ) 64 )
.

Definition solve_return_wit_1 :=
forall (n: Z) (result: Z)  (PreH1 : (StackSequenceCount n result )),
  TT && emp 
|--
  “ (StackSequenceCount n result ) ”
  &&  emp
.

Definition solve_partial_solve_wit_1 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (i = 0)) (PreH2 : (j <= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (0 <= j)) (PreH8 : (j <= (n + 1 ))) (PreH9 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH10 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (i = 0) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_2 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (i = 0)) (PreH3 : (j <= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= j)) (PreH9 : (j <= (n + 1 ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (i = 0) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ( &( "f" ) ) retval ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_3 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (j = 0)) (PreH6 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH7 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH8 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH9 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH10 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH11 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_4 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (j = 0)) (PreH7 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH8 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH10 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH11 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH12 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_5 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = 0)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH13 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (((( &( "f" ) ) + (retval_2 * sizeof(INT)))) # Int  |-> (Znth (retval_2 - 0 ) table 0))
  **  (IntArray.missing_i ( &( "f" ) ) retval_2 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_6 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (j = 0)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH13 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ( &( "f" ) ) retval ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_7 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)) (PreH7 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH8 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH9 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH10 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH11 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH12 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH13 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH14 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_8 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval = ((i * (n + 1 ) ) + j ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (1 <= j)) (PreH7 : (j <= n)) (PreH8 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH9 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH10 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH11 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH12 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH13 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH15 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (n + 1 )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_9 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH10 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH12 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH13 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH14 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH15 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH16 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (((( &( "f" ) ) + (retval_2 * sizeof(INT)))) # Int  |-> (Znth (retval_2 - 0 ) table 0))
  **  (IntArray.missing_i ( &( "f" ) ) retval_2 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_10 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH2 : (retval = ((i * (n + 1 ) ) + j ))) (PreH3 : (0 <= n)) (PreH4 : (n <= 7)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH10 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH11 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH12 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH13 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH14 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH15 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH16 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= (n + 1 )) ”
  &&  “ (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_11 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (((( &( "f" ) ) + (retval_3 * sizeof(INT)))) # Int  |-> (Znth (retval_3 - 0 ) table 0))
  **  (IntArray.missing_i ( &( "f" ) ) retval_3 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_12 :=
forall (n: Z) (table: (@list Z)) (i: Z) (j: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH2 : (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH3 : (retval = ((i * (n + 1 ) ) + j ))) (PreH4 : (0 <= n)) (PreH5 : (n <= 7)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (0 <= ((i * (n + 1 ) ) + j ))) (PreH11 : (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) ))) (PreH12 : (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) ))) (PreH13 : ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH14 : (0 <= ((i * (n + 1 ) ) + (j - 1 ) ))) (PreH15 : (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j ))) (PreH16 : (StackTablePrefix n table ((i * (n + 1 ) ) + j ) )) (PreH17 : forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c ))))))),
  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (retval_3 = ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (retval_2 = (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ (retval = ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + j )) ”
  &&  “ (((i * (n + 1 ) ) + j ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (n + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (n + 1 ) ) + (j + 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (0 <= ((i * (n + 1 ) ) + (j - 1 ) )) ”
  &&  “ (((i * (n + 1 ) ) + (j - 1 ) ) < ((i * (n + 1 ) ) + j )) ”
  &&  “ (StackTablePrefix n table ((i * (n + 1 ) ) + j ) ) ”
  &&  “ forall (r : Z), forall (c : Z), ((((((0 <= r) /\ (r <= n)) /\ (0 <= c)) /\ (c <= n)) /\ (((r * (n + 1 ) ) + c ) < ((i * (n + 1 ) ) + j ))) -> ((0 <= (Znth ((r * (n + 1 ) ) + c ) table 0)) /\ ((Znth ((r * (n + 1 ) ) + c ) table 0) <= (Zpower (2) (((2 * r ) + c )))))) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_missing_i ( &( "f" ) ) retval ((i * (n + 1 ) ) + j ) ((n + 1 ) * (n + 1 ) ) )
  **  (IntArray.seg ( &( "f" ) ) 0 ((i * (n + 1 ) ) + j ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_13 :=
forall (n: Z) (table: (@list Z))  (PreH1 : (0 <= n)) (PreH2 : (n <= 7)) (PreH3 : (0 <= (n * (n + 1 ) ))) (PreH4 : ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH5 : (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) )),
  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) ) ”
  &&  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Definition solve_partial_solve_wit_14 :=
forall (n: Z) (table: (@list Z)) (retval: Z)  (PreH1 : (retval = ((n * (n + 1 ) ) + 0 ))) (PreH2 : (0 <= n)) (PreH3 : (n <= 7)) (PreH4 : (0 <= (n * (n + 1 ) ))) (PreH5 : ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) ))) (PreH6 : (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) )),
  (IntArray.full ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
|--
  “ (retval = ((n * (n + 1 ) ) + 0 )) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 7) ”
  &&  “ (0 <= (n * (n + 1 ) )) ”
  &&  “ ((n * (n + 1 ) ) < ((n + 1 ) * (n + 1 ) )) ”
  &&  “ (StackSequenceCount n (Znth (n * (n + 1 ) ) table 0) ) ”
  &&  (((( &( "f" ) ) + (retval * sizeof(INT)))) # Int  |-> (Znth retval table 0))
  **  (IntArray.missing_i ( &( "f" ) ) retval 0 ((n + 1 ) * (n + 1 ) ) table )
  **  (IntArray.undef_seg ( &( "f" ) ) ((n + 1 ) * (n + 1 ) ) 64 )
.

Module Type VC_Correct.


Axiom proof_of_id_safety_wit_1 : id_safety_wit_1.
Axiom proof_of_id_safety_wit_2 : id_safety_wit_2.
Axiom proof_of_id_safety_wit_3 : id_safety_wit_3.
Axiom proof_of_id_safety_wit_4 : id_safety_wit_4.
Axiom proof_of_id_return_wit_1 : id_return_wit_1.
Axiom proof_of_solve_safety_wit_1 : solve_safety_wit_1.
Axiom proof_of_solve_safety_wit_2 : solve_safety_wit_2.
Axiom proof_of_solve_safety_wit_3 : solve_safety_wit_3.
Axiom proof_of_solve_safety_wit_4 : solve_safety_wit_4.
Axiom proof_of_solve_safety_wit_5 : solve_safety_wit_5.
Axiom proof_of_solve_safety_wit_6 : solve_safety_wit_6.
Axiom proof_of_solve_safety_wit_7 : solve_safety_wit_7.
Axiom proof_of_solve_safety_wit_8 : solve_safety_wit_8.
Axiom proof_of_solve_safety_wit_9 : solve_safety_wit_9.
Axiom proof_of_solve_safety_wit_10 : solve_safety_wit_10.
Axiom proof_of_solve_safety_wit_11 : solve_safety_wit_11.
Axiom proof_of_solve_safety_wit_12 : solve_safety_wit_12.
Axiom proof_of_solve_safety_wit_13 : solve_safety_wit_13.
Axiom proof_of_solve_safety_wit_14 : solve_safety_wit_14.
Axiom proof_of_solve_safety_wit_15 : solve_safety_wit_15.
Axiom proof_of_solve_safety_wit_16 : solve_safety_wit_16.
Axiom proof_of_solve_safety_wit_17 : solve_safety_wit_17.
Axiom proof_of_solve_safety_wit_18 : solve_safety_wit_18.
Axiom proof_of_solve_safety_wit_19 : solve_safety_wit_19.
Axiom proof_of_solve_safety_wit_20 : solve_safety_wit_20.
Axiom proof_of_solve_safety_wit_21 : solve_safety_wit_21.
Axiom proof_of_solve_safety_wit_22 : solve_safety_wit_22.
Axiom proof_of_solve_safety_wit_23 : solve_safety_wit_23.
Axiom proof_of_solve_safety_wit_24 : solve_safety_wit_24.
Axiom proof_of_solve_safety_wit_25 : solve_safety_wit_25.
Axiom proof_of_solve_entail_wit_1 : solve_entail_wit_1.
Axiom proof_of_solve_entail_wit_2 : solve_entail_wit_2.
Axiom proof_of_solve_entail_wit_3 : solve_entail_wit_3.
Axiom proof_of_solve_entail_wit_4 : solve_entail_wit_4.
Axiom proof_of_solve_entail_wit_5_1 : solve_entail_wit_5_1.
Axiom proof_of_solve_entail_wit_5_2 : solve_entail_wit_5_2.
Axiom proof_of_solve_entail_wit_5_3 : solve_entail_wit_5_3.
Axiom proof_of_solve_entail_wit_6 : solve_entail_wit_6.
Axiom proof_of_solve_entail_wit_7 : solve_entail_wit_7.
Axiom proof_of_solve_entail_wit_8 : solve_entail_wit_8.
Axiom proof_of_solve_return_wit_1 : solve_return_wit_1.
Axiom proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1.
Axiom proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2.
Axiom proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3.
Axiom proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4.
Axiom proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5.
Axiom proof_of_solve_partial_solve_wit_6 : solve_partial_solve_wit_6.
Axiom proof_of_solve_partial_solve_wit_7 : solve_partial_solve_wit_7.
Axiom proof_of_solve_partial_solve_wit_8 : solve_partial_solve_wit_8.
Axiom proof_of_solve_partial_solve_wit_9 : solve_partial_solve_wit_9.
Axiom proof_of_solve_partial_solve_wit_10 : solve_partial_solve_wit_10.
Axiom proof_of_solve_partial_solve_wit_11 : solve_partial_solve_wit_11.
Axiom proof_of_solve_partial_solve_wit_12 : solve_partial_solve_wit_12.
Axiom proof_of_solve_partial_solve_wit_13 : solve_partial_solve_wit_13.
Axiom proof_of_solve_partial_solve_wit_14 : solve_partial_solve_wit_14.

End VC_Correct.
