From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P040_81A_plug_in_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i8], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8; i32;  * i8], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s n text )
  **  (CharArray.undef_full out (n + 1 ) )))
  (fun '((_ as s), ((_ as n), (_ as out))) retval =>
  (EX (out_spec: (@list Z)) ,
  “ (Spec text out_spec ) ”
  &&  “ (retval = ((@Zlength Z) (out_spec))) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full out (((@Zlength Z) (out_spec)) + 1 ) ((@app Z) (out_spec) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (out_spec)) + 1 ) (n + 1 ) )))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full s n text )
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "top" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full s n text )
  **  (CharArray.undef_full out (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (stack)))) (PreH11 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top > 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top > 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) = (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ ((top - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top - 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) = (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
|--
  “ ((top + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (top + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> top)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) = (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) = (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top - 1 ))
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "top" ) )) # Int  |-> (top + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (stack)))) (PreH11 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "top" ) )) # Int  |-> top)
  **  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (CharArray.full s n text )
  **  (CharArray.undef_full out (n + 1 ) )
|--
  EX (stack: (@list Z)) ,
  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (0) (text)) stack ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full out 0 stack )
  **  (CharArray.undef_seg out 0 (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  TT && emp 
|--
  “ (Spec ((@sublist Z) (0) (0) (text)) (@nil Z) ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (text: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (Spec ((@sublist Z) (0) (0) (text)) (@nil Z) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (text: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH4 : (n = ((@Zlength Z) (text)))),
  (0 = ((@Zlength Z) ((@nil Z))))
.

Definition solver_entail_wit_2_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) = (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  EX (stack_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= (i + 1 )) ”
  &&  “ ((top - 1 ) = ((@Zlength Z) (stack_2))) ”
  &&  “ (Spec ((@sublist Z) (0) ((i + 1 )) (text)) stack_2 ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full out (top - 1 ) stack_2 )
  **  (CharArray.undef_seg out (top - 1 ) (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) = (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  EX (stack_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (top - 1 )) ”
  &&  “ ((top - 1 ) <= (i + 1 )) ”
  &&  “ ((top - 1 ) = ((@Zlength Z) (stack_2))) ”
  &&  “ (Spec ((@sublist Z) (0) ((i + 1 )) (text)) stack_2 ) ”
  &&  (CharArray.full out (top - 1 ) stack_2 )
  **  (CharArray.undef_seg out (top - 1 ) (n + 1 ) )
).

Definition solver_entail_wit_2_2 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
|--
  EX (stack_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ ((top + 1 ) = ((@Zlength Z) (stack_2))) ”
  &&  “ (Spec ((@sublist Z) (0) ((i + 1 )) (text)) stack_2 ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full out (top + 1 ) stack_2 )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  TT && emp 
|--
  “ (Spec ((@sublist Z) (0) ((i + 1 )) (text)) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) ) ”
  &&  “ ((top + 1 ) = ((@Zlength Z) (((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (Spec ((@sublist Z) (0) ((i + 1 )) (text)) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (text: (@list Z)) (n: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  ((top + 1 ) = ((@Zlength Z) (((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))))))
.

Definition solver_entail_wit_2_3 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
|--
  EX (stack_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (top + 1 )) ”
  &&  “ ((top + 1 ) <= (i + 1 )) ”
  &&  “ ((top + 1 ) = ((@Zlength Z) (stack_2))) ”
  &&  “ (Spec ((@sublist Z) (0) ((i + 1 )) (text)) stack_2 ) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full out (top + 1 ) stack_2 )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  TT && emp 
|--
  “ (Spec ((@sublist Z) (0) ((i + 1 )) (text)) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) ) ”
  &&  “ ((top + 1 ) = ((@Zlength Z) (((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (text: (@list Z)) (n: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (Spec ((@sublist Z) (0) ((i + 1 )) (text)) ((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))) )
.

Definition solver_entail_wit_2_3_split_goal_2 :=
forall (text: (@list Z)) (n: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  ((top + 1 ) = ((@Zlength Z) (((@app Z) (stack) (((@cons Z) ((Znth i text 0)) ((@nil Z))))))))
.

Definition solver_return_wit_1 :=
(
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (stack)))) (PreH11 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
|--
  EX (out_spec: (@list Z)) ,
  “ (Spec text out_spec ) ”
  &&  “ (top = ((@Zlength Z) (out_spec))) ”
  &&  (CharArray.full s n text )
  **  (CharArray.full out (((@Zlength Z) (out_spec)) + 1 ) ((@app Z) (out_spec) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (out_spec)) + 1 ) (n + 1 ) )
) \/
(
forall (text: (@list Z)) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (stack)))) (PreH11 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out (top + 1 ) ((@app Z) (stack) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
|--
  EX (out_spec: (@list Z)) ,
  “ (Spec text out_spec ) ”
  &&  “ (top = ((@Zlength Z) (out_spec))) ”
  &&  (CharArray.full out (((@Zlength Z) (out_spec)) + 1 ) ((@app Z) (out_spec) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (out_spec)) + 1 ) (n + 1 ) )
).

Definition solver_partial_solve_wit_1 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top > 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (top > 0) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (i) (text)) stack ) ”
  &&  (((out + ((top - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (top - 1 ) stack 0))
  **  (CharArray.missing_i out (top - 1 ) 0 top stack )
  **  (CharArray.full s n text )
  **  (CharArray.undef_seg out top (n + 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top > 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full out top stack )
  **  (CharArray.full s n text )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (top > 0) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (i) (text)) stack ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i text 0))
  **  (CharArray.missing_i s i 0 n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (top <= 0) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (i) (text)) stack ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i text 0))
  **  (CharArray.missing_i s i 0 n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (top <= 0)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (text)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= top)) (PreH10 : (top <= i)) (PreH11 : (top = ((@Zlength Z) (stack)))) (PreH12 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (top <= 0) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (i) (text)) stack ) ”
  &&  (((out + (top * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  (CharArray.full out top stack )
.

Definition solver_partial_solve_wit_5 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ ((Znth (top - 1 ) stack 0) <> (Znth i text 0)) ”
  &&  “ (top > 0) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (i) (text)) stack ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i text 0))
  **  (CharArray.missing_i s i 0 n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
.

Definition solver_partial_solve_wit_6 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : ((Znth (top - 1 ) stack 0) <> (Znth i text 0))) (PreH2 : (top > 0)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (text)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (0 <= top)) (PreH11 : (top <= i)) (PreH12 : (top = ((@Zlength Z) (stack)))) (PreH13 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ ((Znth (top - 1 ) stack 0) <> (Znth i text 0)) ”
  &&  “ (top > 0) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (i) (text)) stack ) ”
  &&  (((out + (top * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  (CharArray.full out top stack )
.

Definition solver_partial_solve_wit_7 :=
forall (text: (@list Z)) (s: Z) (n: Z) (out: Z) (stack: (@list Z)) (i: Z) (top: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (text)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= top)) (PreH9 : (top <= i)) (PreH10 : (top = ((@Zlength Z) (stack)))) (PreH11 : (Spec ((@sublist Z) (0) (i) (text)) stack )),
  (CharArray.full s n text )
  **  (CharArray.full out top stack )
  **  (CharArray.undef_seg out top (n + 1 ) )
|--
  “ (i >= n) ”
  &&  “ (n = ((@Zlength Z) (text))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= top) ”
  &&  “ (top <= i) ”
  &&  “ (top = ((@Zlength Z) (stack))) ”
  &&  “ (Spec ((@sublist Z) (0) (i) (text)) stack ) ”
  &&  (((out + (top * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (top + 1 ) (n + 1 ) )
  **  (CharArray.full s n text )
  **  (CharArray.full out top stack )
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
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
