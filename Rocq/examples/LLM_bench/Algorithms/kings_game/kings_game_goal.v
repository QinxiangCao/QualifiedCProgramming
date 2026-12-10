From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.kings_game.kings_game_lib.
Local Open Scope sac.

Module Specs.
Module kings_game.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (input_flat: (@list Z)),
ALL (input: (@list minister)),
HoareFun ([ * i32; i32; i32; i32;  * i32], void)%ctype
  (fun '((_ as ministers), ((_ as n), ((_ as king_left), ((_ as king_right), (_ as ans))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.undef_full ans (2 * n ) )))
  (fun '((_ as ministers), ((_ as n), ((_ as king_left), ((_ as king_right), (_ as ans))))) (_ : unit) =>
  (EX (output_flat: (@list Z))  (output: (@list minister)) ,
  “ (FlatMinisters output_flat output ) ”
  &&  “ (KingsGameResult input king_left output ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) output_flat )))
  F.
End kings_game.
Module swap_ministers.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (flat: (@list Z)),
ALL (ps: (@list minister)),
HoareFun ([ * i32; i32; i32; i32], void)%ctype
  (fun '((_ as a), ((_ as n), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (IntArray.full a (2 * n ) flat )))
  (fun '((_ as a), ((_ as n), ((_ as i), (_ as j)))) (_ : unit) =>
  (“ (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j)) ) ”
  &&  “ (MinisterPermutation ps (minister_swap (ps) (i) (j)) ) ”
  &&  (IntArray.full a (2 * n ) (minister_swap_flat (flat) (i) (j)) )))
  F.
End swap_ministers.
End Specs.

Module FnPtrSpec.
Module kings_game.
Definition default : Assertion :=
  func_ptr_spec ( &( "kings_game" ) ) Specs.kings_game.default.
End kings_game.
Module swap_ministers.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_ministers" ) ) Specs.swap_ministers.default.
End swap_ministers.
End FnPtrSpec.

(*----- Function swap_ministers -----*)

Definition swap_ministers_safety_wit_1 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  ((( &( "tmp_left" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a (2 * n ) flat )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_ministers_safety_wit_2 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  ((( &( "tmp_left" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a (2 * n ) flat )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_3 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  ((( &( "tmp_right" ) )) # Int  |->_)
  **  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition swap_ministers_safety_wit_4 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  ((( &( "tmp_right" ) )) # Int  |->_)
  **  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_ministers_safety_wit_5 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  ((( &( "tmp_right" ) )) # Int  |->_)
  **  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_6 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  ((( &( "tmp_right" ) )) # Int  |->_)
  **  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_ministers_safety_wit_7 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_ministers_safety_wit_8 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_9 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_ministers_safety_wit_10 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_11 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition swap_ministers_safety_wit_12 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition swap_ministers_safety_wit_13 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_14 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_ministers_safety_wit_15 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * j ) + 1 )) ”
.

Definition swap_ministers_safety_wit_16 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_ministers_safety_wit_17 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_18 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_ministers_safety_wit_19 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_ministers_safety_wit_20 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_21 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (((2 * j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * j ) + 1 )) ”
.

Definition swap_ministers_safety_wit_22 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition swap_ministers_safety_wit_23 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition swap_ministers_safety_wit_24 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
  **  ((( &( "tmp_right" ) )) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  ((( &( "tmp_left" ) )) # Int  |-> (Znth (2 * i ) flat 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition swap_ministers_return_wit_1 :=
(
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) (((2 * j ) + 1 )) ((Znth ((2 * i ) + 1 ) flat 0)) (((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))))) )
|--
  “ (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j)) ) ”
  &&  “ (MinisterPermutation ps (minister_swap (ps) (i) (j)) ) ”
  &&  (IntArray.full a (2 * n ) (minister_swap_flat (flat) (i) (j)) )
) \/
(
forall (flat: (@list Z)) (ps: (@list minister)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  TT && emp 
|--
  “ (MinisterPermutation ps (minister_swap (ps) (i) (j)) ) ”
  &&  “ (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j)) ) ”
  &&  “ (((@replace_Znth Z) (((2 * j ) + 1 )) ((Znth ((2 * i ) + 1 ) flat 0)) (((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))))) = (minister_swap_flat (flat) (i) (j))) ”
  &&  emp
).

Definition swap_ministers_return_wit_1_split_goal_1 :=
forall (flat: (@list Z)) (ps: (@list minister)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (MinisterPermutation ps (minister_swap (ps) (i) (j)) )
.

Definition swap_ministers_return_wit_1_split_goal_2 :=
forall (flat: (@list Z)) (ps: (@list minister)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (FlatMinisters (minister_swap_flat (flat) (i) (j)) (minister_swap (ps) (i) (j)) )
.

Definition swap_ministers_return_wit_1_split_goal_3 :=
forall (flat: (@list Z)) (ps: (@list minister)) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (((@replace_Znth Z) (((2 * j ) + 1 )) ((Znth ((2 * i ) + 1 ) flat 0)) (((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))))) = (minister_swap_flat (flat) (i) (j)))
.

Definition swap_ministers_partial_solve_wit_1 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + ((2 * i ) * sizeof(INT)))) # Int  |-> (Znth (2 * i ) flat 0))
  **  (IntArray.missing_i a (2 * i ) 0 (2 * n ) flat )
.

Definition swap_ministers_partial_solve_wit_2 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * i ) + 1 ) flat 0))
  **  (IntArray.missing_i a ((2 * i ) + 1 ) 0 (2 * n ) flat )
.

Definition swap_ministers_partial_solve_wit_3 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + ((2 * j ) * sizeof(INT)))) # Int  |-> (Znth (2 * j ) flat 0))
  **  (IntArray.missing_i a (2 * j ) 0 (2 * n ) flat )
.

Definition swap_ministers_partial_solve_wit_4 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) flat )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a (2 * i ) 0 (2 * n ) flat )
.

Definition swap_ministers_partial_solve_wit_5 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + (((2 * j ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0))
  **  (IntArray.missing_i a ((2 * j ) + 1 ) 0 (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
.

Definition swap_ministers_partial_solve_wit_6 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a ((2 * i ) + 1 ) 0 (2 * n ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) )
.

Definition swap_ministers_partial_solve_wit_7 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + ((2 * j ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a (2 * j ) 0 (2 * n ) ((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))) )
.

Definition swap_ministers_partial_solve_wit_8 :=
forall (flat: (@list Z)) (ps: (@list minister)) (a: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (((@Zlength minister) (ps)) = n)) (PreH8 : (FlatMinisters flat ps )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) )),
  (IntArray.full a (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (ps)) = n) ”
  &&  “ (FlatMinisters flat ps ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (ps)) ) ”
  &&  (((a + (((2 * j ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a ((2 * j ) + 1 ) 0 (2 * n ) ((@replace_Znth Z) ((2 * j )) ((Znth (2 * i ) flat 0)) (((@replace_Znth Z) (((2 * i ) + 1 )) ((Znth ((2 * j ) + 1 ) ((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)) 0)) (((@replace_Znth Z) ((2 * i )) ((Znth (2 * j ) flat 0)) (flat)))))) )
.

(*----- Function kings_game -----*)

Definition kings_game_safety_wit_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.undef_full ans (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= k)) (PreH15 : (k <= (2 * n ))),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
  **  (IntArray.undef_seg ans k (2 * n ) )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition kings_game_safety_wit_3 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= k)) (PreH15 : (k <= (2 * n ))),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
  **  (IntArray.undef_seg ans k (2 * n ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition kings_game_safety_wit_4 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (k < (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (IntArray.seg ans 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (k) (input_flat))) (((@cons Z) ((Znth k input_flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ans (k + 1 ) (2 * n ) )
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition kings_game_safety_wit_5 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (k < (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (IntArray.seg ans 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (k) (input_flat))) (((@cons Z) ((Znth k input_flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ans (k + 1 ) (2 * n ) )
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_6 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (k >= (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  ((( &( "pass" ) )) # Int  |->_)
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
  **  (IntArray.undef_seg ans k (2 * n ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_7 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : (0 <= pass)) (PreH14 : (pass <= (n - 1 ))) (PreH15 : (((@Zlength minister) (cur)) = n)) (PreH16 : (FlatMinisters flat_cur cur )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH18 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH20 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : (MinisterPermutation input cur )) (PreH22 : (BubbleOuterProperty cur n pass )),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition kings_game_safety_wit_8 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : (0 <= pass)) (PreH14 : (pass <= (n - 1 ))) (PreH15 : (((@Zlength minister) (cur)) = n)) (PreH16 : (FlatMinisters flat_cur cur )) (PreH17 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH18 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH20 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : (MinisterPermutation input cur )) (PreH22 : (BubbleOuterProperty cur n pass )),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_9 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition kings_game_safety_wit_10 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : (0 <= pass)) (PreH14 : (pass < (n - 1 ))) (PreH15 : (0 <= j)) (PreH16 : (j <= ((n - 1 ) - pass ))) (PreH17 : (((@Zlength minister) (cur)) = n)) (PreH18 : (FlatMinisters flat_cur cur )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : (MinisterPermutation input cur )) (PreH24 : (BubbleOuterProperty cur n pass )) (PreH25 : (BubbleScanProperty cur n pass j )),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ (((n - 1 ) - pass ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - 1 ) - pass )) ”
.

Definition kings_game_safety_wit_11 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : (0 <= pass)) (PreH14 : (pass < (n - 1 ))) (PreH15 : (0 <= j)) (PreH16 : (j <= ((n - 1 ) - pass ))) (PreH17 : (((@Zlength minister) (cur)) = n)) (PreH18 : (FlatMinisters flat_cur cur )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : (MinisterPermutation input cur )) (PreH24 : (BubbleOuterProperty cur n pass )) (PreH25 : (BubbleScanProperty cur n pass j )),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition kings_game_safety_wit_12 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : (0 <= pass)) (PreH14 : (pass < (n - 1 ))) (PreH15 : (0 <= j)) (PreH16 : (j <= ((n - 1 ) - pass ))) (PreH17 : (((@Zlength minister) (cur)) = n)) (PreH18 : (FlatMinisters flat_cur cur )) (PreH19 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : (MinisterPermutation input cur )) (PreH24 : (BubbleOuterProperty cur n pass )) (PreH25 : (BubbleScanProperty cur n pass j )),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_13 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "left1" ) )) # Int  |->_)
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition kings_game_safety_wit_14 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "left1" ) )) # Int  |->_)
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition kings_game_safety_wit_15 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right1" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((2 * j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * j ) + 1 )) ”
.

Definition kings_game_safety_wit_16 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right1" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition kings_game_safety_wit_17 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right1" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition kings_game_safety_wit_18 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right1" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_19 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "left2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((2 * (j + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (j + 1 ) )) ”
.

Definition kings_game_safety_wit_20 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "left2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition kings_game_safety_wit_21 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "left2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition kings_game_safety_wit_22 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "left2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_23 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((2 * (j + 1 ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * (j + 1 ) ) + 1 )) ”
.

Definition kings_game_safety_wit_24 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((2 * (j + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (j + 1 ) )) ”
.

Definition kings_game_safety_wit_25 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition kings_game_safety_wit_26 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition kings_game_safety_wit_27 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_28 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "right2" ) )) # Int  |->_)
  **  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_29 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) )) ”
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) )) ”
).

Definition kings_game_safety_wit_29_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ) <= INT_MAX) ”
.

Definition kings_game_safety_wit_29_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((INT_MIN) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) )) ”
.

Definition kings_game_safety_wit_30 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) )) ”
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) )) ”
).

Definition kings_game_safety_wit_30_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= INT_MAX) ”
.

Definition kings_game_safety_wit_30_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((INT_MIN) <= ((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) )) ”
.

Definition kings_game_safety_wit_31 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition kings_game_safety_wit_32 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "right2" ) )) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  ((( &( "left2" ) )) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  ((( &( "right1" ) )) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  ((( &( "left1" ) )) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_33 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) (minister_swap_flat (flat_cur) (j) ((j + 1 ))) )
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition kings_game_safety_wit_34 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) (minister_swap_flat (flat_cur) (j) ((j + 1 ))) )
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_35 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition kings_game_safety_wit_36 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_safety_wit_37 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ ((pass + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pass + 1 )) ”
.

Definition kings_game_safety_wit_38 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  ((( &( "ministers" ) )) # Ptr  |-> ministers)
  **  ((( &( "ans" ) )) # Ptr  |-> ans)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "king_left" ) )) # Int  |-> king_left)
  **  ((( &( "king_right" ) )) # Int  |-> king_right)
  **  ((( &( "pass" ) )) # Int  |-> pass)
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition kings_game_entail_wit_1 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.undef_full ans (2 * n ) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (((@Zlength Z) (input_flat)) = (2 * n )) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * n )) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 0 ((@sublist Z) (0) (0) (input_flat)) )
  **  (IntArray.undef_seg ans 0 (2 * n ) )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )),
  TT && emp 
|--
  “ (((@Zlength Z) (input_flat)) = (2 * n )) ”
  &&  “ (((@sublist Z) (0) (0) (input_flat)) = (@nil Z)) ”
  &&  emp
).

Definition kings_game_entail_wit_1_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )),
  (((@Zlength Z) (input_flat)) = (2 * n ))
.

Definition kings_game_entail_wit_1_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 8)) (PreH3 : (1 <= king_left)) (PreH4 : (king_left <= 10)) (PreH5 : (1 <= king_right)) (PreH6 : (king_right <= 10)) (PreH7 : (((@Zlength minister) (input)) = n)) (PreH8 : (FlatMinisters input_flat input )) (PreH9 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH10 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )),
  (((@sublist Z) (0) (0) (input_flat)) = (@nil Z))
.

Definition kings_game_entail_wit_2 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (k < (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (IntArray.seg ans 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (k) (input_flat))) (((@cons Z) ((Znth k input_flat 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ans (k + 1 ) (2 * n ) )
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (((@Zlength Z) (input_flat)) = (2 * n )) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (2 * n )) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 (k + 1 ) ((@sublist Z) (0) ((k + 1 )) (input_flat)) )
  **  (IntArray.undef_seg ans (k + 1 ) (2 * n ) )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (k: Z)  (PreH1 : (k < (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (k) (input_flat))) (((@cons Z) ((Znth k input_flat 0)) ((@nil Z))))) = ((@sublist Z) (0) ((k + 1 )) (input_flat))) ”
  &&  emp
).

Definition kings_game_entail_wit_2_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (k: Z)  (PreH1 : (k < (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (((@app Z) (((@sublist Z) (0) (k) (input_flat))) (((@cons Z) ((Znth k input_flat 0)) ((@nil Z))))) = ((@sublist Z) (0) ((k + 1 )) (input_flat)))
.

Definition kings_game_entail_wit_3 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (k >= (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
  **  (IntArray.undef_seg ans k (2 * n ) )
|--
  EX (flat_cur: (@list Z))  (cur: (@list minister)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (((@Zlength minister) (cur)) = n) ”
  &&  “ (FlatMinisters flat_cur cur ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ (MinisterPermutation input cur ) ”
  &&  “ (BubbleOuterProperty cur n 0 ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (k: Z)  (PreH1 : (k >= (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  TT && emp 
|--
  “ (BubbleOuterProperty input n 0 ) ”
  &&  “ (MinisterPermutation input input ) ”
  &&  “ (FlatMinisters ((@sublist Z) (0) (k) (input_flat)) input ) ”
  &&  emp
).

Definition kings_game_entail_wit_3_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (k: Z)  (PreH1 : (k >= (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (BubbleOuterProperty input n 0 )
.

Definition kings_game_entail_wit_3_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (k: Z)  (PreH1 : (k >= (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (MinisterPermutation input input )
.

Definition kings_game_entail_wit_3_split_goal_3 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (k: Z)  (PreH1 : (k >= (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (FlatMinisters ((@sublist Z) (0) (k) (input_flat)) input )
.

Definition kings_game_entail_wit_4 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  EX (flat_cur_2: (@list Z))  (cur_2: (@list minister)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur_2)) = n) ”
  &&  “ (FlatMinisters flat_cur_2 cur_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ (MinisterPermutation input cur_2 ) ”
  &&  “ (BubbleOuterProperty cur_2 n pass ) ”
  &&  “ (BubbleScanProperty cur_2 n pass 0 ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur_2 )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  TT && emp 
|--
  “ (BubbleScanProperty input n pass 0 ) ”
  &&  “ (BubbleOuterProperty input n pass ) ”
  &&  “ (MinisterPermutation input input ) ”
  &&  “ (FlatMinisters flat_cur input ) ”
  &&  emp
).

Definition kings_game_entail_wit_4_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  (BubbleScanProperty input n pass 0 )
.

Definition kings_game_entail_wit_4_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  (BubbleOuterProperty input n pass )
.

Definition kings_game_entail_wit_4_split_goal_3 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  (MinisterPermutation input input )
.

Definition kings_game_entail_wit_4_split_goal_4 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  (FlatMinisters flat_cur input )
.

Definition kings_game_entail_wit_5_1 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) (minister_swap_flat (flat_cur) (j) ((j + 1 ))) )
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  EX (flat_cur_2: (@list Z))  (cur_2: (@list minister)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur_2)) = n) ”
  &&  “ (FlatMinisters flat_cur_2 cur_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ (MinisterPermutation input cur_2 ) ”
  &&  “ (BubbleOuterProperty cur_2 n pass ) ”
  &&  “ (BubbleScanProperty cur_2 n pass (j + 1 ) ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur_2 )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  TT && emp 
|--
  “ (BubbleScanProperty input n pass (j + 1 ) ) ”
  &&  “ (BubbleOuterProperty input n pass ) ”
  &&  “ (MinisterPermutation input input ) ”
  &&  “ (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) input ) ”
  &&  emp
).

Definition kings_game_entail_wit_5_1_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  (BubbleScanProperty input n pass (j + 1 ) )
.

Definition kings_game_entail_wit_5_1_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  (BubbleOuterProperty input n pass )
.

Definition kings_game_entail_wit_5_1_split_goal_3 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  (MinisterPermutation input input )
.

Definition kings_game_entail_wit_5_1_split_goal_4 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) (minister_swap (cur) (j) ((j + 1 ))) )) (PreH2 : (MinisterPermutation cur (minister_swap (cur) (j) ((j + 1 ))) )) (PreH3 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH4 : (j < ((n - 1 ) - pass ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 8)) (PreH7 : (1 <= king_left)) (PreH8 : (king_left <= 10)) (PreH9 : (1 <= king_right)) (PreH10 : (king_right <= 10)) (PreH11 : (((@Zlength minister) (input)) = n)) (PreH12 : (FlatMinisters input_flat input )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH15 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH16 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH17 : (0 <= pass)) (PreH18 : (pass < (n - 1 ))) (PreH19 : (0 <= j)) (PreH20 : (j <= ((n - 1 ) - pass ))) (PreH21 : (((@Zlength minister) (cur)) = n)) (PreH22 : (FlatMinisters flat_cur cur )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH25 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH26 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH27 : (MinisterPermutation input cur )) (PreH28 : (BubbleOuterProperty cur n pass )) (PreH29 : (BubbleScanProperty cur n pass j )),
  (FlatMinisters (minister_swap_flat (flat_cur) (j) ((j + 1 ))) input )
.

Definition kings_game_entail_wit_5_2 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  EX (flat_cur_2: (@list Z))  (cur_2: (@list minister)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur_2)) = n) ”
  &&  “ (FlatMinisters flat_cur_2 cur_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ (MinisterPermutation input cur_2 ) ”
  &&  “ (BubbleOuterProperty cur_2 n pass ) ”
  &&  “ (BubbleScanProperty cur_2 n pass (j + 1 ) ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur_2 )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  TT && emp 
|--
  “ (BubbleScanProperty input n pass (j + 1 ) ) ”
  &&  “ (BubbleOuterProperty input n pass ) ”
  &&  “ (MinisterPermutation input input ) ”
  &&  “ (FlatMinisters flat_cur input ) ”
  &&  emp
).

Definition kings_game_entail_wit_5_2_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (BubbleScanProperty input n pass (j + 1 ) )
.

Definition kings_game_entail_wit_5_2_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (BubbleOuterProperty input n pass )
.

Definition kings_game_entail_wit_5_2_split_goal_3 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (MinisterPermutation input input )
.

Definition kings_game_entail_wit_5_2_split_goal_4 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) <= ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (FlatMinisters flat_cur input )
.

Definition kings_game_entail_wit_6 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  EX (flat_cur_2: (@list Z))  (cur_2: (@list minister)) ,
  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= (pass + 1 )) ”
  &&  “ ((pass + 1 ) <= (n - 1 )) ”
  &&  “ (((@Zlength minister) (cur_2)) = n) ”
  &&  “ (FlatMinisters flat_cur_2 cur_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur_2)) ) ”
  &&  “ (MinisterPermutation input cur_2 ) ”
  &&  “ (BubbleOuterProperty cur_2 n (pass + 1 ) ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur_2 )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  TT && emp 
|--
  “ (BubbleOuterProperty input n (pass + 1 ) ) ”
  &&  “ (MinisterPermutation input input ) ”
  &&  “ (FlatMinisters flat_cur input ) ”
  &&  emp
).

Definition kings_game_entail_wit_6_split_goal_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (BubbleOuterProperty input n (pass + 1 ) )
.

Definition kings_game_entail_wit_6_split_goal_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (MinisterPermutation input input )
.

Definition kings_game_entail_wit_6_split_goal_3 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j >= ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (FlatMinisters flat_cur input )
.

Definition kings_game_return_wit_1 :=
(
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  EX (output_flat: (@list Z))  (output: (@list minister)) ,
  “ (FlatMinisters output_flat output ) ”
  &&  “ (KingsGameResult input king_left output ) ”
  &&  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) output_flat )
) \/
(
forall (input_flat: (@list Z)) (input: (@list minister)) (n: Z) (king_left: Z) (king_right: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z)  (PreH1 : (pass >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass <= (n - 1 ))) (PreH16 : (((@Zlength minister) (cur)) = n)) (PreH17 : (FlatMinisters flat_cur cur )) (PreH18 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH19 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH22 : (MinisterPermutation input cur )) (PreH23 : (BubbleOuterProperty cur n pass )),
  TT && emp 
|--
  EX (output: (@list minister)) ,
  “ (FlatMinisters flat_cur output ) ”
  &&  “ (KingsGameResult input king_left output ) ”
  &&  emp
).

Definition kings_game_partial_solve_wit_1 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (k < (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
  **  (IntArray.undef_seg ans k (2 * n ) )
|--
  “ (k < (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (((@Zlength Z) (input_flat)) = (2 * n )) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (2 * n )) ”
  &&  (((ministers + (k * sizeof(INT)))) # Int  |-> (Znth k input_flat 0))
  **  (IntArray.missing_i ministers k 0 (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
  **  (IntArray.undef_seg ans k (2 * n ) )
.

Definition kings_game_partial_solve_wit_2 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (k: Z)  (PreH1 : (k < (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (((@Zlength Z) (input_flat)) = (2 * n ))) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= k)) (PreH16 : (k <= (2 * n ))),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
  **  (IntArray.undef_seg ans k (2 * n ) )
|--
  “ (k < (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (((@Zlength Z) (input_flat)) = (2 * n )) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (2 * n )) ”
  &&  (((ans + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ans (k + 1 ) (2 * n ) )
  **  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.seg ans 0 k ((@sublist Z) (0) (k) (input_flat)) )
.

Definition kings_game_partial_solve_wit_3 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ministers (2 * n ) input_flat )
  **  (IntArray.full ans (2 * n ) flat_cur )
|--
  “ (j < ((n - 1 ) - pass )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur)) = n) ”
  &&  “ (FlatMinisters flat_cur cur ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ (MinisterPermutation input cur ) ”
  &&  “ (BubbleOuterProperty cur n pass ) ”
  &&  “ (BubbleScanProperty cur n pass j ) ”
  &&  (((ans + ((2 * j ) * sizeof(INT)))) # Int  |-> (Znth (2 * j ) flat_cur 0))
  **  (IntArray.missing_i ans (2 * j ) 0 (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
.

Definition kings_game_partial_solve_wit_4 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (j < ((n - 1 ) - pass )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur)) = n) ”
  &&  “ (FlatMinisters flat_cur cur ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ (MinisterPermutation input cur ) ”
  &&  “ (BubbleOuterProperty cur n pass ) ”
  &&  “ (BubbleScanProperty cur n pass j ) ”
  &&  (((ans + (((2 * j ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * j ) + 1 ) flat_cur 0))
  **  (IntArray.missing_i ans ((2 * j ) + 1 ) 0 (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
.

Definition kings_game_partial_solve_wit_5 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (j < ((n - 1 ) - pass )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur)) = n) ”
  &&  “ (FlatMinisters flat_cur cur ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ (MinisterPermutation input cur ) ”
  &&  “ (BubbleOuterProperty cur n pass ) ”
  &&  “ (BubbleScanProperty cur n pass j ) ”
  &&  (((ans + ((2 * (j + 1 ) ) * sizeof(INT)))) # Int  |-> (Znth (2 * (j + 1 ) ) flat_cur 0))
  **  (IntArray.missing_i ans (2 * (j + 1 ) ) 0 (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
.

Definition kings_game_partial_solve_wit_6 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (j < ((n - 1 ) - pass ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 8)) (PreH4 : (1 <= king_left)) (PreH5 : (king_left <= 10)) (PreH6 : (1 <= king_right)) (PreH7 : (king_right <= 10)) (PreH8 : (((@Zlength minister) (input)) = n)) (PreH9 : (FlatMinisters input_flat input )) (PreH10 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH11 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH13 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : (0 <= pass)) (PreH15 : (pass < (n - 1 ))) (PreH16 : (0 <= j)) (PreH17 : (j <= ((n - 1 ) - pass ))) (PreH18 : (((@Zlength minister) (cur)) = n)) (PreH19 : (FlatMinisters flat_cur cur )) (PreH20 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH21 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH23 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : (MinisterPermutation input cur )) (PreH25 : (BubbleOuterProperty cur n pass )) (PreH26 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (j < ((n - 1 ) - pass )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur)) = n) ”
  &&  “ (FlatMinisters flat_cur cur ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ (MinisterPermutation input cur ) ”
  &&  “ (BubbleOuterProperty cur n pass ) ”
  &&  “ (BubbleScanProperty cur n pass j ) ”
  &&  (((ans + (((2 * (j + 1 ) ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0))
  **  (IntArray.missing_i ans ((2 * (j + 1 ) ) + 1 ) 0 (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
.

Definition kings_game_partial_solve_wit_7 :=
forall (input_flat: (@list Z)) (input: (@list minister)) (ministers: Z) (n: Z) (king_left: Z) (king_right: Z) (ans: Z) (flat_cur: (@list Z)) (cur: (@list minister)) (pass: Z) (j: Z)  (PreH1 : (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) ))) (PreH2 : (j < ((n - 1 ) - pass ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 8)) (PreH5 : (1 <= king_left)) (PreH6 : (king_left <= 10)) (PreH7 : (1 <= king_right)) (PreH8 : (king_right <= 10)) (PreH9 : (((@Zlength minister) (input)) = n)) (PreH10 : (FlatMinisters input_flat input )) (PreH11 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) )) (PreH12 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) )) (PreH13 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) )) (PreH14 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) )) (PreH15 : (0 <= pass)) (PreH16 : (pass < (n - 1 ))) (PreH17 : (0 <= j)) (PreH18 : (j <= ((n - 1 ) - pass ))) (PreH19 : (((@Zlength minister) (cur)) = n)) (PreH20 : (FlatMinisters flat_cur cur )) (PreH21 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) )) (PreH22 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) )) (PreH23 : ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) )) (PreH24 : ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) )) (PreH25 : (MinisterPermutation input cur )) (PreH26 : (BubbleOuterProperty cur n pass )) (PreH27 : (BubbleScanProperty cur n pass j )),
  (IntArray.full ans (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
|--
  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength minister) (cur)) = n) ”
  &&  “ (FlatMinisters flat_cur cur ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ (((Znth (2 * j ) flat_cur 0) * (Znth ((2 * j ) + 1 ) flat_cur 0) ) > ((Znth (2 * (j + 1 ) ) flat_cur 0) * (Znth ((2 * (j + 1 ) ) + 1 ) flat_cur 0) )) ”
  &&  “ (j < ((n - 1 ) - pass )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (1 <= king_left) ”
  &&  “ (king_left <= 10) ”
  &&  “ (1 <= king_right) ”
  &&  “ (king_right <= 10) ”
  &&  “ (((@Zlength minister) (input)) = n) ”
  &&  “ (FlatMinisters input_flat input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (input)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (input)) ) ”
  &&  “ (0 <= pass) ”
  &&  “ (pass < (n - 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((n - 1 ) - pass )) ”
  &&  “ (((@Zlength minister) (cur)) = n) ”
  &&  “ (FlatMinisters flat_cur cur ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_left) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ ((@Forall Z) (Z.ge (10)) ((@map minister Z) (minister_right) (cur)) ) ”
  &&  “ (MinisterPermutation input cur ) ”
  &&  “ (BubbleOuterProperty cur n pass ) ”
  &&  “ (BubbleScanProperty cur n pass j ) ”
  &&  (IntArray.full ans (2 * n ) flat_cur )
  **  (IntArray.full ministers (2 * n ) input_flat )
.

Module Type VC_Correct.


Axiom proof_of_swap_ministers_safety_wit_1 : swap_ministers_safety_wit_1.
Axiom proof_of_swap_ministers_safety_wit_2 : swap_ministers_safety_wit_2.
Axiom proof_of_swap_ministers_safety_wit_3 : swap_ministers_safety_wit_3.
Axiom proof_of_swap_ministers_safety_wit_4 : swap_ministers_safety_wit_4.
Axiom proof_of_swap_ministers_safety_wit_5 : swap_ministers_safety_wit_5.
Axiom proof_of_swap_ministers_safety_wit_6 : swap_ministers_safety_wit_6.
Axiom proof_of_swap_ministers_safety_wit_7 : swap_ministers_safety_wit_7.
Axiom proof_of_swap_ministers_safety_wit_8 : swap_ministers_safety_wit_8.
Axiom proof_of_swap_ministers_safety_wit_9 : swap_ministers_safety_wit_9.
Axiom proof_of_swap_ministers_safety_wit_10 : swap_ministers_safety_wit_10.
Axiom proof_of_swap_ministers_safety_wit_11 : swap_ministers_safety_wit_11.
Axiom proof_of_swap_ministers_safety_wit_12 : swap_ministers_safety_wit_12.
Axiom proof_of_swap_ministers_safety_wit_13 : swap_ministers_safety_wit_13.
Axiom proof_of_swap_ministers_safety_wit_14 : swap_ministers_safety_wit_14.
Axiom proof_of_swap_ministers_safety_wit_15 : swap_ministers_safety_wit_15.
Axiom proof_of_swap_ministers_safety_wit_16 : swap_ministers_safety_wit_16.
Axiom proof_of_swap_ministers_safety_wit_17 : swap_ministers_safety_wit_17.
Axiom proof_of_swap_ministers_safety_wit_18 : swap_ministers_safety_wit_18.
Axiom proof_of_swap_ministers_safety_wit_19 : swap_ministers_safety_wit_19.
Axiom proof_of_swap_ministers_safety_wit_20 : swap_ministers_safety_wit_20.
Axiom proof_of_swap_ministers_safety_wit_21 : swap_ministers_safety_wit_21.
Axiom proof_of_swap_ministers_safety_wit_22 : swap_ministers_safety_wit_22.
Axiom proof_of_swap_ministers_safety_wit_23 : swap_ministers_safety_wit_23.
Axiom proof_of_swap_ministers_safety_wit_24 : swap_ministers_safety_wit_24.
Axiom proof_of_swap_ministers_return_wit_1 : swap_ministers_return_wit_1.
Axiom proof_of_swap_ministers_partial_solve_wit_1 : swap_ministers_partial_solve_wit_1.
Axiom proof_of_swap_ministers_partial_solve_wit_2 : swap_ministers_partial_solve_wit_2.
Axiom proof_of_swap_ministers_partial_solve_wit_3 : swap_ministers_partial_solve_wit_3.
Axiom proof_of_swap_ministers_partial_solve_wit_4 : swap_ministers_partial_solve_wit_4.
Axiom proof_of_swap_ministers_partial_solve_wit_5 : swap_ministers_partial_solve_wit_5.
Axiom proof_of_swap_ministers_partial_solve_wit_6 : swap_ministers_partial_solve_wit_6.
Axiom proof_of_swap_ministers_partial_solve_wit_7 : swap_ministers_partial_solve_wit_7.
Axiom proof_of_swap_ministers_partial_solve_wit_8 : swap_ministers_partial_solve_wit_8.
Axiom proof_of_kings_game_safety_wit_1 : kings_game_safety_wit_1.
Axiom proof_of_kings_game_safety_wit_2 : kings_game_safety_wit_2.
Axiom proof_of_kings_game_safety_wit_3 : kings_game_safety_wit_3.
Axiom proof_of_kings_game_safety_wit_4 : kings_game_safety_wit_4.
Axiom proof_of_kings_game_safety_wit_5 : kings_game_safety_wit_5.
Axiom proof_of_kings_game_safety_wit_6 : kings_game_safety_wit_6.
Axiom proof_of_kings_game_safety_wit_7 : kings_game_safety_wit_7.
Axiom proof_of_kings_game_safety_wit_8 : kings_game_safety_wit_8.
Axiom proof_of_kings_game_safety_wit_9 : kings_game_safety_wit_9.
Axiom proof_of_kings_game_safety_wit_10 : kings_game_safety_wit_10.
Axiom proof_of_kings_game_safety_wit_11 : kings_game_safety_wit_11.
Axiom proof_of_kings_game_safety_wit_12 : kings_game_safety_wit_12.
Axiom proof_of_kings_game_safety_wit_13 : kings_game_safety_wit_13.
Axiom proof_of_kings_game_safety_wit_14 : kings_game_safety_wit_14.
Axiom proof_of_kings_game_safety_wit_15 : kings_game_safety_wit_15.
Axiom proof_of_kings_game_safety_wit_16 : kings_game_safety_wit_16.
Axiom proof_of_kings_game_safety_wit_17 : kings_game_safety_wit_17.
Axiom proof_of_kings_game_safety_wit_18 : kings_game_safety_wit_18.
Axiom proof_of_kings_game_safety_wit_19 : kings_game_safety_wit_19.
Axiom proof_of_kings_game_safety_wit_20 : kings_game_safety_wit_20.
Axiom proof_of_kings_game_safety_wit_21 : kings_game_safety_wit_21.
Axiom proof_of_kings_game_safety_wit_22 : kings_game_safety_wit_22.
Axiom proof_of_kings_game_safety_wit_23 : kings_game_safety_wit_23.
Axiom proof_of_kings_game_safety_wit_24 : kings_game_safety_wit_24.
Axiom proof_of_kings_game_safety_wit_25 : kings_game_safety_wit_25.
Axiom proof_of_kings_game_safety_wit_26 : kings_game_safety_wit_26.
Axiom proof_of_kings_game_safety_wit_27 : kings_game_safety_wit_27.
Axiom proof_of_kings_game_safety_wit_28 : kings_game_safety_wit_28.
Axiom proof_of_kings_game_safety_wit_29 : kings_game_safety_wit_29.
Axiom proof_of_kings_game_safety_wit_30 : kings_game_safety_wit_30.
Axiom proof_of_kings_game_safety_wit_31 : kings_game_safety_wit_31.
Axiom proof_of_kings_game_safety_wit_32 : kings_game_safety_wit_32.
Axiom proof_of_kings_game_safety_wit_33 : kings_game_safety_wit_33.
Axiom proof_of_kings_game_safety_wit_34 : kings_game_safety_wit_34.
Axiom proof_of_kings_game_safety_wit_35 : kings_game_safety_wit_35.
Axiom proof_of_kings_game_safety_wit_36 : kings_game_safety_wit_36.
Axiom proof_of_kings_game_safety_wit_37 : kings_game_safety_wit_37.
Axiom proof_of_kings_game_safety_wit_38 : kings_game_safety_wit_38.
Axiom proof_of_kings_game_entail_wit_1 : kings_game_entail_wit_1.
Axiom proof_of_kings_game_entail_wit_2 : kings_game_entail_wit_2.
Axiom proof_of_kings_game_entail_wit_3 : kings_game_entail_wit_3.
Axiom proof_of_kings_game_entail_wit_4 : kings_game_entail_wit_4.
Axiom proof_of_kings_game_entail_wit_5_1 : kings_game_entail_wit_5_1.
Axiom proof_of_kings_game_entail_wit_5_2 : kings_game_entail_wit_5_2.
Axiom proof_of_kings_game_entail_wit_6 : kings_game_entail_wit_6.
Axiom proof_of_kings_game_return_wit_1 : kings_game_return_wit_1.
Axiom proof_of_kings_game_partial_solve_wit_1 : kings_game_partial_solve_wit_1.
Axiom proof_of_kings_game_partial_solve_wit_2 : kings_game_partial_solve_wit_2.
Axiom proof_of_kings_game_partial_solve_wit_3 : kings_game_partial_solve_wit_3.
Axiom proof_of_kings_game_partial_solve_wit_4 : kings_game_partial_solve_wit_4.
Axiom proof_of_kings_game_partial_solve_wit_5 : kings_game_partial_solve_wit_5.
Axiom proof_of_kings_game_partial_solve_wit_6 : kings_game_partial_solve_wit_6.
Axiom proof_of_kings_game_partial_solve_wit_7 : kings_game_partial_solve_wit_7.

End VC_Correct.
